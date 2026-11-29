/-
Copyright 2026 Eonwoo Yoo.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import LinearArboricityCubic.Defs
import Mathlib

/-!
# Proof of Akiyama–Exoo–Harary (1981): Cubic Graphs Have Linear Arboricity Two

We prove that every finite nonempty 3-regular graph `G` has `linearArboricity G = 2`:
1. Any finite subcubic graph (`∀ v, G.degree v ≤ 3`) admits a 2-edge-partition `(R, B)`
   with max degree ≤ 2 in both colors, constructed via a max-cut 2-vertex-coloring and
   Hall's marriage theorem on each side of the bipartite crossing subgraph.
2. Minimizing `Nat.card R.ConnectedComponent + Nat.card B.ConnectedComponent` over all
   such max-degree-2 partitions forces both `R` and `B` to be acyclic (hence linear forests):
   any monochromatic cycle has three consecutive vertices of opposite-color degree ≤ 1, which
   cannot all lie in the same opposite-color component, so flipping a suitable cycle edge
   strictly decreases the total component count.
3. For nonempty 3-regular `G`, neither 0 nor 1 linear forests suffice, giving `la(G) = 2`.
-/

namespace LinearArboricityCubicProof

open LinearArboricityConjecture SimpleGraph

variable {V : Type} [Fintype V]

/-- A 2-edge-partition of `G` into spanning subgraphs `R` and `B`, each of max degree ≤ 2. -/
private structure DegTwoDecomp (G : SimpleGraph V) where
  R : SimpleGraph V
  B : SimpleGraph V
  hR_le : R ≤ G
  hB_le : B ≤ G
  hdisj : ∀ u v, ¬ (R.Adj u v ∧ B.Adj u v)
  hcov : ∀ u v, G.Adj u v → R.Adj u v ∨ B.Adj u v
  hR_deg : ∀ v, (R.neighborSet v).ncard ≤ 2
  hB_deg : ∀ v, (B.neighborSet v).ncard ≤ 2

private def DegTwoDecomp.swap {G : SimpleGraph V} (D : DegTwoDecomp G) : DegTwoDecomp G where
  R := D.B
  B := D.R
  hR_le := D.hB_le
  hB_le := D.hR_le
  hdisj := fun u v h => D.hdisj u v ⟨h.2, h.1⟩
  hcov := fun u v h => (D.hcov u v h).symm
  hR_deg := D.hB_deg
  hB_deg := D.hR_deg

omit [Fintype V] in
private lemma DegTwoDecomp.neighborSet_union {G : SimpleGraph V} (D : DegTwoDecomp G) (v : V) :
    D.R.neighborSet v ∪ D.B.neighborSet v = G.neighborSet v := by
  ext w
  simp only [Set.mem_union, mem_neighborSet]
  constructor
  · rintro (h | h)
    · exact D.hR_le h
    · exact D.hB_le h
  · exact D.hcov v w

omit [Fintype V] in
private lemma DegTwoDecomp.neighborSet_disjoint {G : SimpleGraph V} (D : DegTwoDecomp G) (v : V) :
    Disjoint (D.R.neighborSet v) (D.B.neighborSet v) := by
  rw [Set.disjoint_left]
  intro w hR hB
  exact D.hdisj v w ⟨hR, hB⟩

private lemma ncard_neighborSet_eq_degree (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← G.card_neighborFinset_eq_degree, ← Set.ncard_coe_finset (G.neighborFinset v),
    G.coe_neighborFinset v]

private lemma DegTwoDecomp.deg_add {G : SimpleGraph V} [DecidableRel G.Adj]
    (D : DegTwoDecomp G) (v : V) :
    (D.R.neighborSet v).ncard + (D.B.neighborSet v).ncard = G.degree v := by
  rw [← Set.ncard_union_eq (D.neighborSet_disjoint v) (Set.toFinite _) (Set.toFinite _),
    D.neighborSet_union v, ncard_neighborSet_eq_degree]

/- Part 1: Existence of a max-degree-2 partition for subcubic graphs -/

private def monoPairs (G : SimpleGraph V) [DecidableRel G.Adj] (c : V → Bool) : ℕ :=
  ∑ u : V, ∑ w : V, if G.Adj u w ∧ c u = c w then 1 else 0

private lemma monoPairs_flip (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (c : V → Bool) (v : V) :
    let same := ((G.neighborFinset v).filter (fun w => c w = c v)).card
    let diff := ((G.neighborFinset v).filter (fun w => c w ≠ c v)).card
    monoPairs G (Function.update c v (!c v)) + 2 * same = monoPairs G c + 2 * diff := by
  dsimp only [monoPairs]
  set c' := Function.update c v (!c v)
  have hc'_v : c' v = !c v := Function.update_self v (!c v) c
  have hc'_ne : ∀ u, u ≠ v → c' u = c u := fun u hu => Function.update_of_ne hu (!c v) c
  have hterm : ∀ u w : V,
      (if G.Adj u w ∧ c' u = c' w then (1 : ℕ) else 0) +
        (if (G.Adj u w ∧ c u = c w) ∧ (u = v ∨ w = v) then 1 else 0) =
      (if G.Adj u w ∧ c u = c w then 1 else 0) +
        (if (G.Adj u w ∧ c u ≠ c w) ∧ (u = v ∨ w = v) then 1 else 0) := by
    intro u w
    by_cases hadj : G.Adj u w
    · have hne : u ≠ w := G.ne_of_adj hadj
      by_cases huv : u = v
      · subst huv
        have hwv : w ≠ u := hne.symm
        simp only [hadj, true_and, true_or, and_true, hc'_v, hc'_ne w hwv]
        cases c u <;> cases c w <;> simp
      · by_cases hwv : w = v
        · subst hwv
          simp only [hadj, true_and, or_true, and_true, hc'_v, hc'_ne u huv]
          cases c u <;> cases c w <;> simp
        · simp only [hadj, true_and, huv, hwv, or_self, and_false, hc'_ne u huv, hc'_ne w hwv]
    · simp [hadj]
  have hsum :
      (∑ u : V, ∑ w : V, if G.Adj u w ∧ c' u = c' w then (1 : ℕ) else 0) +
      (∑ u : V, ∑ w : V, if (G.Adj u w ∧ c u = c w) ∧ (u = v ∨ w = v) then 1 else 0) =
      (∑ u : V, ∑ w : V, if G.Adj u w ∧ c u = c w then (1 : ℕ) else 0) +
      (∑ u : V, ∑ w : V, if (G.Adj u w ∧ c u ≠ c w) ∧ (u = v ∨ w = v) then 1 else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun w _ => hterm u w
  have hcount : ∀ (P : V → V → Prop) [DecidableRel P]
      (hPsym : ∀ x y, P x y ↔ P y x) (hPne : ∀ x y, P x y → x ≠ y),
      (∑ u : V, ∑ w : V, if P u w ∧ (u = v ∨ w = v) then (1 : ℕ) else 0) =
      2 * ((Finset.univ : Finset V).filter (fun w => P v w)).card := by
    intro P _ hPsym hPne
    have hsplit : ∀ u w : V,
        (if P u w ∧ (u = v ∨ w = v) then (1 : ℕ) else 0) =
        (if P u w ∧ u = v then 1 else 0) + (if P u w ∧ w = v then 1 else 0) := by
      intro u w
      by_cases hp : P u w
      · have hne := hPne u w hp
        by_cases hu : u = v
        · have hw : w ≠ v := fun h => hne (hu.trans h.symm)
          simp [hu, hw]
        · by_cases hw : w = v
          · simp [hu, hw]
          · simp [hu, hw]
      · simp [hp]
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h1 : (∑ u : V, ∑ w : V, if P u w ∧ u = v then (1 : ℕ) else 0) =
        ((Finset.univ : Finset V).filter (fun w => P v w)).card := by
      rw [Finset.sum_eq_single v]
      · simp [Finset.sum_boole]
      · intro u _ huv
        exact Finset.sum_eq_zero fun w _ => by simp [huv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    have h2 : (∑ u : V, ∑ w : V, if P u w ∧ w = v then (1 : ℕ) else 0) =
        ((Finset.univ : Finset V).filter (fun w => P v w)).card := by
      rw [Finset.sum_comm, Finset.sum_eq_single v]
      · simp only [and_true, Finset.sum_boole, Nat.cast_id]
        congr 1; ext u; simp [hPsym u v]
      · intro w _ hwv
        exact Finset.sum_eq_zero fun u _ => by simp [hwv]
      · intro hv; exact absurd (Finset.mem_univ v) hv
    omega
  have hsame := hcount (fun u w => G.Adj u w ∧ c u = c w)
    (fun x y => by simp [G.adj_comm, eq_comm]) (fun x y h => G.ne_of_adj h.1)
  have hdiff := hcount (fun u w => G.Adj u w ∧ c u ≠ c w)
    (fun x y => by simp [G.adj_comm, ne_comm]) (fun x y h => G.ne_of_adj h.1)
  have hsame_eq : ((Finset.univ : Finset V).filter (fun w => G.Adj v w ∧ c v = c w)).card =
      ((G.neighborFinset v).filter (fun w => c w = c v)).card := by
    congr 1; ext w; simp [mem_neighborFinset, eq_comm]
  have hdiff_eq : ((Finset.univ : Finset V).filter (fun w => G.Adj v w ∧ c v ≠ c w)).card =
      ((G.neighborFinset v).filter (fun w => c w ≠ c v)).card := by
    congr 1; ext w; simp [mem_neighborFinset, ne_comm]
  rw [hsame, hsame_eq, hdiff, hdiff_eq] at hsum
  exact hsum

private lemma card_filter_add_not {α : Type*} [DecidableEq α] (s : Finset α)
    (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter (fun x => ¬ p x)).card = s.card := by
  rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter.mpr fun _ _ h hn => hn h)]
  congr 1; ext x; simp only [Finset.mem_union, Finset.mem_filter]; tauto

private lemma exists_max_cut_coloring (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (hdeg : ∀ v, G.degree v ≤ 3) :
    ∃ c : V → Bool, ∀ v : V,
      ((G.neighborFinset v).filter (fun w => c w = c v)).card ≤ 1 := by
  obtain ⟨c, _, hcmin⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (V → Bool)) (monoPairs G) Finset.univ_nonempty
  refine ⟨c, fun v => ?_⟩
  have hmin : monoPairs G c ≤ monoPairs G (Function.update c v (!c v)) :=
    hcmin _ (Finset.mem_univ _)
  have hflip := monoPairs_flip G c v
  have hpart :
      ((G.neighborFinset v).filter (fun w => c w = c v)).card +
      ((G.neighborFinset v).filter (fun w => c w ≠ c v)).card = G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    exact card_filter_add_not (G.neighborFinset v) (fun w => c w = c v)
  have hv := hdeg v
  omega

private lemma exists_degTwoDecomp (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) :
    Nonempty (DegTwoDecomp G) := by
  classical
  obtain ⟨c, hc⟩ := exists_max_cut_coloring G hdeg
  let M : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ c u = c v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩ }
  let H : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ c u ≠ c v
      symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
      loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩ }
  have hM_le : M ≤ G := fun _ _ h => h.1
  have hH_le : H ≤ G := fun _ _ h => h.1
  have hM_deg : ∀ v, (M.neighborSet v).ncard ≤ 1 := by
    intro v
    have hset : M.neighborSet v = ((G.neighborFinset v).filter (fun w => c w = c v) : Set V) := by
      ext w
      simp [M, mem_neighborFinset, eq_comm]
    rw [hset, Set.ncard_coe_finset]
    exact hc v
  have hH_deg : ∀ v, (H.neighborFinset v).card ≤ 3 := by
    intro v
    calc (H.neighborFinset v).card
        ≤ (G.neighborFinset v).card := Finset.card_le_card (fun w hw => by
          rw [mem_neighborFinset] at hw ⊢; exact hH_le hw)
      _ = G.degree v := G.card_neighborFinset_eq_degree v
      _ ≤ 3 := hdeg v
  have hMH_add : ∀ v, (M.neighborSet v).ncard + (H.neighborFinset v).card = G.degree v := by
    intro v
    have hM_eq : (M.neighborSet v).ncard =
        ((G.neighborFinset v).filter (fun w => c w = c v)).card := by
      have : M.neighborSet v = ((G.neighborFinset v).filter (fun w => c w = c v) : Set V) := by
        ext w; simp [M, mem_neighborFinset, eq_comm]
      rw [this, Set.ncard_coe_finset]
    have hH_eq : (H.neighborFinset v).card =
        ((G.neighborFinset v).filter (fun w => c w ≠ c v)).card := by
      congr 1; ext w; simp [H, mem_neighborFinset, ne_comm]
    rw [hM_eq, hH_eq, ← G.card_neighborFinset_eq_degree]
    exact card_filter_add_not (G.neighborFinset v) (fun w => c w = c v)
  -- Hall's marriage theorem on each side for vertices of H-degree 3
  have hall_side : ∀ b : Bool,
      let S : Finset V := Finset.univ.filter (fun v => c v = b ∧ (H.neighborFinset v).card = 3)
      ∃ f : S → V, Function.Injective f ∧ ∀ x : S, H.Adj x.1 (f x) := by
    intro b S
    have hcond : ∀ s : Finset S, s.card ≤ (s.biUnion (fun x => H.neighborFinset x.1)).card := by
      intro s
      set T := s.biUnion (fun x => H.neighborFinset x.1)
      have hLHS : (∑ x ∈ s, ∑ y ∈ T, if H.Adj x.1 y then (1 : ℕ) else 0) = 3 * s.card := by
        have hinner : ∀ x ∈ s, (∑ y ∈ T, if H.Adj x.1 y then (1 : ℕ) else 0) = 3 := by
          intro x hx
          have hsub : H.neighborFinset x.1 ⊆ T :=
            Finset.subset_biUnion_of_mem (fun z : S => H.neighborFinset z.1) hx
          have hfil : T.filter (fun y => H.Adj x.1 y) = H.neighborFinset x.1 := by
            ext y
            simp only [Finset.mem_filter, mem_neighborFinset]
            exact ⟨fun h => h.2, fun h => ⟨hsub (by simpa [mem_neighborFinset] using h), h⟩⟩
          rw [Finset.sum_boole, Nat.cast_id, hfil]
          exact (Finset.mem_filter.mp x.2).2.2
        rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
      have hRHS : (∑ x ∈ s, ∑ y ∈ T, if H.Adj x.1 y then (1 : ℕ) else 0) ≤ 3 * T.card := by
        rw [Finset.sum_comm]
        calc ∑ y ∈ T, ∑ x ∈ s, (if H.Adj x.1 y then (1 : ℕ) else 0)
            ≤ ∑ _y ∈ T, 3 := by
              refine Finset.sum_le_sum fun y _ => ?_
              rw [Finset.sum_boole, Nat.cast_id]
              have hinj : ((s.filter (fun x => H.Adj x.1 y)).image Subtype.val).card =
                  (s.filter (fun x => H.Adj x.1 y)).card :=
                Finset.card_image_of_injective _ Subtype.val_injective
              rw [← hinj]
              calc ((s.filter (fun x => H.Adj x.1 y)).image Subtype.val).card
                  ≤ (H.neighborFinset y).card := by
                    refine Finset.card_le_card fun z hz => ?_
                    rcases Finset.mem_image.mp hz with ⟨x, hx, rfl⟩
                    rw [mem_neighborFinset]
                    exact (Finset.mem_filter.mp hx).2.symm
                _ ≤ 3 := hH_deg y
          _ = 3 * T.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
      omega
    obtain ⟨f, hfinj, hfmem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective
        (t := fun x : S => H.neighborFinset x.1)).mp hcond
    exact ⟨f, hfinj, fun x => (mem_neighborFinset H x.1 (f x)).mp (hfmem x)⟩
  let SF : Finset V := Finset.univ.filter (fun v => c v = false ∧ (H.neighborFinset v).card = 3)
  let ST : Finset V := Finset.univ.filter (fun v => c v = true ∧ (H.neighborFinset v).card = 3)
  obtain ⟨fF, hfF_inj, hfF_adj⟩ := hall_side false
  obtain ⟨fT, hfT_inj, hfT_adj⟩ := hall_side true
  let MF : SimpleGraph V :=
    { Adj := fun u v => (∃ h : u ∈ SF, fF ⟨u, h⟩ = v) ∨ (∃ h : v ∈ SF, fF ⟨v, h⟩ = u)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨by
        rintro v (⟨h, hv⟩ | ⟨h, hv⟩)
        · exact H.ne_of_adj (hv ▸ hfF_adj ⟨v, h⟩) rfl
        · exact H.ne_of_adj (hv ▸ hfF_adj ⟨v, h⟩) rfl⟩ }
  let MT : SimpleGraph V :=
    { Adj := fun u v => (∃ h : u ∈ ST, fT ⟨u, h⟩ = v) ∨ (∃ h : v ∈ ST, fT ⟨v, h⟩ = u)
      symm := ⟨fun _ _ h => h.symm⟩
      loopless := ⟨by
        rintro v (⟨h, hv⟩ | ⟨h, hv⟩)
        · exact H.ne_of_adj (hv ▸ hfT_adj ⟨v, h⟩) rfl
        · exact H.ne_of_adj (hv ▸ hfT_adj ⟨v, h⟩) rfl⟩ }
  have hMF_le_H : MF ≤ H := by
    rintro u v (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact hfF_adj ⟨u, h⟩
    · exact (hfF_adj ⟨v, h⟩).symm
  have hMT_le_H : MT ≤ H := by
    rintro u v (⟨h, rfl⟩ | ⟨h, rfl⟩)
    · exact hfT_adj ⟨u, h⟩
    · exact (hfT_adj ⟨v, h⟩).symm
  have hMF_color : ∀ x : SF, c (fF x) = true := by
    intro x
    have hx : c x.1 = false := (Finset.mem_filter.mp x.2).2.1
    have hne : c x.1 ≠ c (fF x) := (hfF_adj x).2
    cases h : c (fF x) <;> simp_all
  have hMT_color : ∀ x : ST, c (fT x) = false := by
    intro x
    have hx : c x.1 = true := (Finset.mem_filter.mp x.2).2.1
    have hne : c x.1 ≠ c (fT x) := (hfT_adj x).2
    cases h : c (fT x) <;> simp_all
  have hMF_deg : ∀ v, (MF.neighborSet v).ncard ≤ 1 := by
    intro v
    rw [Set.ncard_le_one_iff]
    intro w₁ w₂ hw₁ hw₂
    simp only [mem_neighborSet, MF] at hw₁ hw₂
    rcases hw₁ with ⟨h1, rfl⟩ | ⟨h1, heq1⟩
    · rcases hw₂ with ⟨h2, rfl⟩ | ⟨h2, heq2⟩
      · rfl
      · exfalso
        have hv1 : c v = false := (Finset.mem_filter.mp h1).2.1
        have hv2 : c v = true := heq2 ▸ hMF_color ⟨w₂, h2⟩
        simp_all
    · rcases hw₂ with ⟨h2, rfl⟩ | ⟨h2, heq2⟩
      · exfalso
        have hv1 : c v = true := heq1 ▸ hMF_color ⟨w₁, h1⟩
        have hv2 : c v = false := (Finset.mem_filter.mp h2).2.1
        simp_all
      · exact congrArg Subtype.val (hfF_inj (heq1.trans heq2.symm))
  have hMT_deg : ∀ v, (MT.neighborSet v).ncard ≤ 1 := by
    intro v
    rw [Set.ncard_le_one_iff]
    intro w₁ w₂ hw₁ hw₂
    simp only [mem_neighborSet, MT] at hw₁ hw₂
    rcases hw₁ with ⟨h1, rfl⟩ | ⟨h1, heq1⟩
    · rcases hw₂ with ⟨h2, rfl⟩ | ⟨h2, heq2⟩
      · rfl
      · exfalso
        have hv1 : c v = true := (Finset.mem_filter.mp h1).2.1
        have hv2 : c v = false := heq2 ▸ hMT_color ⟨w₂, h2⟩
        simp_all
    · rcases hw₂ with ⟨h2, rfl⟩ | ⟨h2, heq2⟩
      · exfalso
        have hv1 : c v = false := heq1 ▸ hMT_color ⟨w₁, h1⟩
        have hv2 : c v = true := (Finset.mem_filter.mp h2).2.1
        simp_all
      · exact congrArg Subtype.val (hfT_inj (heq1.trans heq2.symm))
  let R : SimpleGraph V := M ⊔ (MF ⊔ MT)
  let B : SimpleGraph V :=
    { Adj := fun u v => G.Adj u v ∧ ¬ R.Adj u v
      symm := ⟨fun _ _ h => ⟨h.1.symm, fun hr => h.2 hr.symm⟩⟩
      loopless := ⟨fun _ h => G.ne_of_adj h.1 rfl⟩ }
  have hR_le : R ≤ G := sup_le hM_le (sup_le (hMF_le_H.trans hH_le) (hMT_le_H.trans hH_le))
  have hB_le : B ≤ G := fun _ _ h => h.1
  have hB_le_H : B ≤ H := by
    intro u v hB
    refine ⟨hB.1, fun hceq => hB.2 (Or.inl ⟨hB.1, hceq⟩)⟩
  have hR_nb : ∀ v, R.neighborSet v = M.neighborSet v ∪ MF.neighborSet v ∪ MT.neighborSet v := by
    intro v; ext w
    simp [R, mem_neighborSet, or_assoc]
  have hR_deg : ∀ v, (R.neighborSet v).ncard ≤ 2 := by
    intro v
    cases hcv : c v
    · by_cases hvS : v ∈ SF
      · have hH3 : (H.neighborFinset v).card = 3 := (Finset.mem_filter.mp hvS).2.2
        have hM0 : (M.neighborSet v).ncard = 0 := by
          have := hMH_add v; have := hdeg v; omega
        have hMempty : M.neighborSet v = ∅ :=
          (Set.ncard_eq_zero (Set.toFinite _)).mp hM0
        rw [hR_nb v, hMempty, Set.empty_union]
        calc (MF.neighborSet v ∪ MT.neighborSet v).ncard
            ≤ (MF.neighborSet v).ncard + (MT.neighborSet v).ncard := Set.ncard_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add (hMF_deg v) (hMT_deg v)
      · have hMFempty : MF.neighborSet v = ∅ := by
          ext w
          simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false, MF]
          rintro (⟨h, _⟩ | ⟨h, hw⟩)
          · exact hvS h
          · have : c v = true := hw ▸ hMF_color ⟨w, h⟩
            simp_all
        rw [hR_nb v, hMFempty, Set.union_empty]
        calc (M.neighborSet v ∪ MT.neighborSet v).ncard
            ≤ (M.neighborSet v).ncard + (MT.neighborSet v).ncard := Set.ncard_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add (hM_deg v) (hMT_deg v)
    · by_cases hvS : v ∈ ST
      · have hH3 : (H.neighborFinset v).card = 3 := (Finset.mem_filter.mp hvS).2.2
        have hM0 : (M.neighborSet v).ncard = 0 := by
          have := hMH_add v; have := hdeg v; omega
        have hMempty : M.neighborSet v = ∅ :=
          (Set.ncard_eq_zero (Set.toFinite _)).mp hM0
        rw [hR_nb v, hMempty, Set.empty_union]
        calc (MF.neighborSet v ∪ MT.neighborSet v).ncard
            ≤ (MF.neighborSet v).ncard + (MT.neighborSet v).ncard := Set.ncard_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add (hMF_deg v) (hMT_deg v)
      · have hMTempty : MT.neighborSet v = ∅ := by
          ext w
          simp only [mem_neighborSet, Set.mem_empty_iff_false, iff_false, MT]
          rintro (⟨h, _⟩ | ⟨h, hw⟩)
          · exact hvS h
          · have : c v = false := hw ▸ hMT_color ⟨w, h⟩
            simp_all
        rw [hR_nb v, hMTempty, Set.union_empty]
        calc (M.neighborSet v ∪ MF.neighborSet v).ncard
            ≤ (M.neighborSet v).ncard + (MF.neighborSet v).ncard := Set.ncard_union_le _ _
          _ ≤ 1 + 1 := Nat.add_le_add (hM_deg v) (hMF_deg v)
  have hB_deg : ∀ v, (B.neighborSet v).ncard ≤ 2 := by
    intro v
    by_cases hH3 : (H.neighborFinset v).card = 3
    · have hR_pos : 1 ≤ (R.neighborSet v).ncard := by
        cases hcv : c v
        · have hvS : v ∈ SF := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv, hH3⟩
          have hmem : fF ⟨v, hvS⟩ ∈ R.neighborSet v :=
            Or.inr (Or.inl (Or.inl ⟨hvS, rfl⟩))
          exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨_, hmem⟩
        · have hvS : v ∈ ST := Finset.mem_filter.mpr ⟨Finset.mem_univ v, hcv, hH3⟩
          have hmem : fT ⟨v, hvS⟩ ∈ R.neighborSet v :=
            Or.inr (Or.inr (Or.inl ⟨hvS, rfl⟩))
          exact Set.ncard_pos (Set.toFinite _) |>.mpr ⟨_, hmem⟩
      have hunion : R.neighborSet v ∪ B.neighborSet v = G.neighborSet v := by
        ext w; simp only [Set.mem_union, mem_neighborSet, B]
        exact ⟨fun h => h.elim (fun hr => hR_le hr) (fun hb => hb.1),
          fun hg => by by_cases hr : R.Adj v w; exact Or.inl hr; exact Or.inr ⟨hg, hr⟩⟩
      have hdisj : Disjoint (R.neighborSet v) (B.neighborSet v) := by
        rw [Set.disjoint_left]; intro w hr hb; exact hb.2 hr
      have hsum : (R.neighborSet v).ncard + (B.neighborSet v).ncard = G.degree v := by
        rw [← Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _), hunion,
          ncard_neighborSet_eq_degree]
      have hv := hdeg v
      omega
    · have hH2 : (H.neighborFinset v).card ≤ 2 := by have := hH_deg v; omega
      calc (B.neighborSet v).ncard
          ≤ (H.neighborSet v).ncard :=
            Set.ncard_le_ncard (fun w hw => hB_le_H hw) (Set.toFinite _)
        _ = (H.neighborFinset v).card := by
            rw [← Set.ncard_coe_finset (H.neighborFinset v), H.coe_neighborFinset v]
        _ ≤ 2 := hH2
  exact ⟨{
    R := R
    B := B
    hR_le := hR_le
    hB_le := hB_le
    hdisj := fun _ _ h => h.2.2 h.1
    hcov := fun u v h => by
      by_cases hr : R.Adj u v
      · exact Or.inl hr
      · exact Or.inr ⟨h, hr⟩
    hR_deg := hR_deg
    hB_deg := hB_deg }⟩

/- Part 2: At-Most-Two-Endpoints Lemma for max-degree-2 graphs -/

private lemma two_le_ncard_neighborSet {G : SimpleGraph V} {v x y : V}
    (hx : G.Adj v x) (hy : G.Adj v y) (hne : x ≠ y) :
    2 ≤ (G.neighborSet v).ncard := by
  have hsub : ({x, y} : Set V) ⊆ G.neighborSet v := by
    intro z hz
    rcases hz with rfl | rfl
    · exact hx
    · exact hy
  calc 2 = ({x, y} : Set V).ncard := (Set.ncard_pair hne).symm
    _ ≤ (G.neighborSet v).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)

private lemma eq_of_ncard_neighborSet_le_one {G : SimpleGraph V} {v x y : V}
    (hdeg : (G.neighborSet v).ncard ≤ 1) (hx : G.Adj v x) (hy : G.Adj v y) : x = y := by
  by_contra hne
  have := two_le_ncard_neighborSet hx hy hne
  omega

private lemma eq_of_ncard_neighborSet_le_two {G : SimpleGraph V} {v p x y : V}
    (hdeg : (G.neighborSet v).ncard ≤ 2)
    (hp : G.Adj v p) (hx : G.Adj v x) (hy : G.Adj v y)
    (hxp : x ≠ p) (hyp : y ≠ p) : x = y := by
  by_contra hxy
  have hsub : ({p, x, y} : Set V) ⊆ G.neighborSet v := by
    intro z hz
    rcases hz with rfl | rfl | rfl
    · exact hp
    · exact hx
    · exact hy
  have hcard : ({p, x, y} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hxp.symm, hyp.symm]),
      Set.ncard_pair hxy]
  have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
  omega

private lemma path_end_eq_of_prev {B : SimpleGraph V}
    (hB : ∀ v, (B.neighborSet v).ncard ≤ 2)
    {u a c : V} (P : B.Walk u a) (Q : B.Walk u c)
    (hP : P.IsPath) (hQ : Q.IsPath)
    {prev : V} (hprev : B.Adj prev u)
    (hPprev : prev ∉ P.support) (hQprev : prev ∉ Q.support)
    (ha : (B.neighborSet a).ncard ≤ 1) (hc : (B.neighborSet c).ncard ≤ 1) :
    a = c := by
  induction P generalizing prev with
  | nil =>
    cases Q with
    | nil => rfl
    | cons hQ1 Q' =>
      rename_i u' y
      have hne : prev ≠ y := by
        intro heq
        apply hQprev
        subst heq
        simp [Walk.support_cons]
      have h2 := two_le_ncard_neighborSet hprev.symm hQ1 hne
      omega
  | @cons u x a hP1 P' ih =>
    cases Q with
    | nil =>
      have hne : prev ≠ x := by
        intro heq
        apply hPprev
        subst heq
        simp [Walk.support_cons]
      have h2 := two_le_ncard_neighborSet hprev.symm hP1 hne
      omega
    | @cons _ y _ hQ1 Q' =>
      have hxp : x ≠ prev := by
        intro heq; apply hPprev; subst heq; simp [Walk.support_cons]
      have hyp : y ≠ prev := by
        intro heq; apply hQprev; subst heq; simp [Walk.support_cons]
      have hxy : x = y := eq_of_ncard_neighborSet_le_two (hB u) hprev.symm hP1 hQ1 hxp hyp
      subst hxy
      have hP' : P'.IsPath := hP.of_cons
      have hQ' : Q'.IsPath := hQ.of_cons
      have huP : u ∉ P'.support := (List.nodup_cons.mp hP.support_nodup).1
      have huQ : u ∉ Q'.support := (List.nodup_cons.mp hQ.support_nodup).1
      exact ih Q' hP' hQ' hP1 huP huQ ha

private lemma not_both_reachable_of_deg_le_one {B : SimpleGraph V}
    (hB : ∀ v, (B.neighborSet v).ncard ≤ 2)
    {v₀ v₁ v₂ : V} (h01 : v₀ ≠ v₁) (h12 : v₁ ≠ v₂) (h02 : v₀ ≠ v₂)
    (hd0 : (B.neighborSet v₀).ncard ≤ 1)
    (hd1 : (B.neighborSet v₁).ncard ≤ 1)
    (hd2 : (B.neighborSet v₂).ncard ≤ 1)
    (hr01 : B.Reachable v₁ v₀) (hr12 : B.Reachable v₁ v₂) : False := by
  obtain ⟨P, hP⟩ := hr01.exists_isPath
  obtain ⟨Q, hQ⟩ := hr12.exists_isPath
  cases P with
  | nil => exact h01 rfl
  | @cons _ x _ hP1 P' =>
    cases Q with
    | nil => exact h12 rfl
    | @cons _ y _ hQ1 Q' =>
      have hxy : x = y := eq_of_ncard_neighborSet_le_one hd1 hP1 hQ1
      subst hxy
      have hv1P : v₁ ∉ P'.support := (List.nodup_cons.mp hP.support_nodup).1
      have hv1Q : v₁ ∉ Q'.support := (List.nodup_cons.mp hQ.support_nodup).1
      exact h02 (path_end_eq_of_prev hB P' Q' hP.of_cons hQ.of_cons hP1 hv1P hv1Q hd0 hd2)

/- Part 3: Edge flip on a monochromatic cycle strictly reduces component count -/

private lemma natCard_lt_of_surj_not_inj {α β : Type*} [Finite α] [Finite β]
    (f : α → β) (hsurj : Function.Surjective f) (hninj : ¬ Function.Injective f) :
    Nat.card β < Nat.card α := by
  have := Fintype.ofFinite α
  have := Fintype.ofFinite β
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  have hle : Fintype.card β ≤ Fintype.card α := Fintype.card_le_of_surjective f hsurj
  by_contra hnot
  have heq : Fintype.card α = Fintype.card β := by omega
  exact hninj ((Fintype.bijective_iff_surjective_and_card f).mpr ⟨hsurj, heq⟩).1

omit [Fintype V] in
private lemma lift_walk_avoid_edge {R R' : SimpleGraph V} {x y : V}
    (hR' : ∀ u v, R.Adj u v → s(u, v) ≠ s(x, y) → R'.Adj u v)
    {a b : V} (W : R.Walk a b) (hW : s(x, y) ∉ W.edges) :
    R'.Reachable a b := by
  induction W with
  | nil => exact Reachable.refl _
  | @cons u v w huv W' ih =>
    simp only [Walk.edges_cons, List.mem_cons, not_or] at hW
    have hstep : R'.Adj u v := hR' u v huv (Ne.symm hW.1)
    exact hstep.reachable.trans (ih hW.2)

private lemma flip_edge_reduces_measure {G : SimpleGraph V}
    (D : DegTwoDecomp G) {x y : V}
    (hxy : D.R.Adj x y)
    (hwalk : ∃ W : D.R.Walk x y, s(x, y) ∉ W.edges)
    (hBx : (D.B.neighborSet x).ncard ≤ 1)
    (hBy : (D.B.neighborSet y).ncard ≤ 1)
    (hnr : ¬ D.B.Reachable x y) :
    ∃ D' : DegTwoDecomp G,
      Nat.card D'.R.ConnectedComponent + Nat.card D'.B.ConnectedComponent <
      Nat.card D.R.ConnectedComponent + Nat.card D.B.ConnectedComponent := by
  have hne : x ≠ y := D.R.ne_of_adj hxy
  let R' : SimpleGraph V :=
    { Adj := fun u v => D.R.Adj u v ∧ s(u, v) ≠ s(x, y)
      symm := ⟨fun _ _ h => ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
      loopless := ⟨fun _ h => D.R.ne_of_adj h.1 rfl⟩ }
  let B' : SimpleGraph V :=
    { Adj := fun u v => D.B.Adj u v ∨ s(u, v) = s(x, y)
      symm := ⟨fun _ _ h => h.elim (fun hb => Or.inl hb.symm)
        (fun hs => Or.inr (by rw [Sym2.eq_swap]; exact hs))⟩
      loopless := ⟨by
        intro v h
        rcases h with hb | hs
        · exact D.B.ne_of_adj hb rfl
        · rw [Sym2.eq_iff] at hs
          rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact hne rfl⟩ }
  have hR'_le_R : R' ≤ D.R := fun _ _ h => h.1
  have hB_le_B' : D.B ≤ B' := fun _ _ h => Or.inl h
  have hR'_le : R' ≤ G := hR'_le_R.trans D.hR_le
  have hB'_le : B' ≤ G := by
    rintro u v (hb | hs)
    · exact D.hB_le hb
    · rw [Sym2.eq_iff] at hs
      rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact D.hR_le hxy
      · exact (D.hR_le hxy).symm
  have hdisj' : ∀ u v, ¬ (R'.Adj u v ∧ B'.Adj u v) := by
    rintro u v ⟨⟨hRuv, hne_e⟩, hBuv | heq_e⟩
    · exact D.hdisj u v ⟨hRuv, hBuv⟩
    · exact hne_e heq_e
  have hcov' : ∀ u v, G.Adj u v → R'.Adj u v ∨ B'.Adj u v := by
    intro u v hG
    by_cases he : s(u, v) = s(x, y)
    · exact Or.inr (Or.inr he)
    · rcases D.hcov u v hG with hR | hB
      · exact Or.inl ⟨hR, he⟩
      · exact Or.inr (Or.inl hB)
  have hR'_deg : ∀ v, (R'.neighborSet v).ncard ≤ 2 := fun v =>
    (Set.ncard_le_ncard (fun _ hw => hR'_le_R hw) (Set.toFinite _)).trans (D.hR_deg v)
  have hB'_deg : ∀ v, (B'.neighborSet v).ncard ≤ 2 := by
    intro v
    by_cases hvx : v = x
    · subst hvx
      have hsub : B'.neighborSet v ⊆ insert y (D.B.neighborSet v) := by
        intro w hw
        rcases hw with hb | hs
        · exact Set.mem_insert_of_mem _ hb
        · rw [Sym2.eq_iff] at hs
          rcases hs with ⟨_, rfl⟩ | ⟨hvy, _⟩
          · exact Set.mem_insert _ _
          · exact absurd hvy hne
      calc (B'.neighborSet v).ncard
          ≤ (insert y (D.B.neighborSet v)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ (D.B.neighborSet v).ncard + 1 := Set.ncard_insert_le _ _
        _ ≤ 2 := by omega
    · by_cases hvy : v = y
      · subst hvy
        have hsub : B'.neighborSet v ⊆ insert x (D.B.neighborSet v) := by
          intro w hw
          rcases hw with hb | hs
          · exact Set.mem_insert_of_mem _ hb
          · rw [Sym2.eq_iff] at hs
            rcases hs with ⟨hvx', _⟩ | ⟨_, rfl⟩
            · exact absurd hvx' hne.symm
            · exact Set.mem_insert _ _
        calc (B'.neighborSet v).ncard
            ≤ (insert x (D.B.neighborSet v)).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
          _ ≤ (D.B.neighborSet v).ncard + 1 := Set.ncard_insert_le _ _
          _ ≤ 2 := by omega
      · have heq : B'.neighborSet v = D.B.neighborSet v := by
          ext w
          simp only [mem_neighborSet, B']
          constructor
          · rintro (hb | hs)
            · exact hb
            · rw [Sym2.eq_iff] at hs
              rcases hs with ⟨h1, _⟩ | ⟨h1, _⟩
              · exact absurd h1 hvx
              · exact absurd h1 hvy
          · exact Or.inl
        rw [heq]
        exact D.hB_deg v
  -- Same connected components for R' and D.R
  obtain ⟨W, hW⟩ := hwalk
  have hW_reach : R'.Reachable x y :=
    lift_walk_avoid_edge (R' := R') (fun _ _ h1 h2 => ⟨h1, h2⟩) W hW
  have hreach_iff : ∀ u v, R'.Reachable u v ↔ D.R.Reachable u v := by
    intro u v
    constructor
    · intro h
      exact h.mono hR'_le_R
    · rintro ⟨p⟩
      induction p with
      | nil => exact Reachable.refl _
      | @cons a b c hab _ ih =>
        have hstep : R'.Reachable a b := by
          by_cases hs : s(a, b) = s(x, y)
          · rw [Sym2.eq_iff] at hs
            rcases hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
            · exact hW_reach
            · exact hW_reach.symm
          · exact Adj.reachable (show R'.Adj a b from ⟨hab, hs⟩)
        exact hstep.trans ih
  have hR_card : Nat.card R'.ConnectedComponent = Nat.card D.R.ConnectedComponent := by
    let e : R'.ConnectedComponent ≃ D.R.ConnectedComponent :=
      { toFun := Quot.lift D.R.connectedComponentMk (fun _ _ h =>
          ConnectedComponent.eq.mpr ((hreach_iff _ _).mp h))
        invFun := Quot.lift R'.connectedComponentMk (fun _ _ h =>
          ConnectedComponent.eq.mpr ((hreach_iff _ _).mpr h))
        left_inv := fun c => Quot.inductionOn c (fun _ => rfl)
        right_inv := fun c => Quot.inductionOn c (fun _ => rfl) }
    exact Nat.card_congr e
  -- Strictly fewer connected components for B' than D.B
  have hDB_surj : Function.Surjective D.B.connectedComponentMk := fun c => Quot.exists_rep c
  have hB'_surj : Function.Surjective B'.connectedComponentMk := fun c => Quot.exists_rep c
  have : Finite D.B.ConnectedComponent := Finite.of_surjective _ hDB_surj
  have : Finite B'.ConnectedComponent := Finite.of_surjective _ hB'_surj
  let φ : D.B.ConnectedComponent → B'.ConnectedComponent :=
    Quot.lift B'.connectedComponentMk (fun _ _ h =>
      ConnectedComponent.eq.mpr (h.mono hB_le_B'))
  have hφ_surj : Function.Surjective φ := by
    intro c
    obtain ⟨v, rfl⟩ := hB'_surj c
    exact ⟨D.B.connectedComponentMk v, rfl⟩
  have hφ_ninj : ¬ Function.Injective φ := by
    intro hinj
    have hxy_B' : B'.Adj x y := Or.inr rfl
    have hfeq : φ (D.B.connectedComponentMk x) = φ (D.B.connectedComponentMk y) :=
      ConnectedComponent.eq.mpr hxy_B'.reachable
    have hceq : D.B.connectedComponentMk x = D.B.connectedComponentMk y := hinj hfeq
    exact hnr (ConnectedComponent.eq.mp hceq)
  have hB_card : Nat.card B'.ConnectedComponent < Nat.card D.B.ConnectedComponent :=
    natCard_lt_of_surj_not_inj φ hφ_surj hφ_ninj
  refine ⟨{
    R := R'
    B := B'
    hR_le := hR'_le
    hB_le := hB'_le
    hdisj := hdisj'
    hcov := hcov'
    hR_deg := hR'_deg
    hB_deg := hB'_deg }, ?_⟩
  dsimp only
  omega

private lemma cycle_gives_smaller_decomp {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) (D : DegTwoDecomp G)
    {v₀ : V} (c : D.R.Walk v₀ v₀) (hc : c.IsCycle) :
    ∃ D' : DegTwoDecomp G,
      Nat.card D'.R.ConnectedComponent + Nat.card D'.B.ConnectedComponent <
      Nat.card D.R.ConnectedComponent + Nat.card D.B.ConnectedComponent := by
  have hlen3 : 3 ≤ c.length := hc.three_le_length
  cases c with
  | nil => simp at hlen3
  | @cons _ v₁ _ h01 c₁ =>
    cases c₁ with
    | nil => simp at hlen3
    | @cons _ v₂ _ h12 p =>
      have hp_len : 1 ≤ p.length := by simp at hlen3; omega
      have h01_ne : v₀ ≠ v₁ := D.R.ne_of_adj h01
      have h12_ne : v₁ ≠ v₂ := D.R.ne_of_adj h12
      cases p with
      | nil => simp at hp_len
      | @cons _ u _ h2u p' =>
        have hsup_nodup : (v₁ :: v₂ :: u :: p'.support.tail).Nodup := by
          have h := hc.support_nodup
          simpa [Walk.support_cons] using h
        have hv0_mem_tail : v₀ ∈ u :: p'.support.tail := by
          have h1 : v₀ ∈ p'.support := Walk.end_mem_support p'
          cases p' with
          | nil => exact List.mem_cons_self
          | cons _ _ => exact List.mem_cons_of_mem _ (by simp [Walk.support_cons] at h1 ⊢)
        have h02_ne : v₀ ≠ v₂ := by
          intro heq
          have hv2_not : v₂ ∉ u :: p'.support.tail :=
            (List.nodup_cons.mp (List.nodup_cons.mp hsup_nodup).2).1
          exact hv2_not (heq ▸ hv0_mem_tail)
        have hedges_nodup : (s(v₀, v₁) :: s(v₁, v₂) :: s(v₂, u) :: p'.edges).Nodup := by
          have h := hc.edges_nodup
          simpa [Walk.edges_cons] using h
        have hRdeg1 : 2 ≤ (D.R.neighborSet v₁).ncard :=
          two_le_ncard_neighborSet h01.symm h12 h02_ne
        have hRdeg2 : 2 ≤ (D.R.neighborSet v₂).ncard := by
          have hu_ne : v₁ ≠ u := by
            intro heq
            have hnot : s(v₁, v₂) ∉ s(v₂, u) :: p'.edges :=
              (List.nodup_cons.mp (List.nodup_cons.mp hedges_nodup).2).1
            apply hnot
            exact List.mem_cons.mpr (Or.inl (by rw [heq, Sym2.eq_swap]))
          exact two_le_ncard_neighborSet h12.symm h2u hu_ne
        have hRdeg0 : 2 ≤ (D.R.neighborSet v₀).ncard := by
          set q := Walk.cons h2u p'
          have hq_rev_len : 1 ≤ q.reverse.length := by simp [q]
          cases hrev : q.reverse with
          | nil => simp [hrev] at hq_rev_len
          | @cons _ w _ h0w q' =>
            have hmem_e : s(v₀, w) ∈ q.edges := by
              have h1 : s(v₀, w) ∈ q.reverse.edges := by
                rw [hrev]; exact List.mem_cons_self
              simpa [Walk.edges_reverse] using h1
            have hw_ne : v₁ ≠ w := by
              intro heq
              have hnot : s(v₀, v₁) ∉ s(v₁, v₂) :: q.edges := by
                simpa [q] using (List.nodup_cons.mp hedges_nodup).1
              apply hnot
              exact List.mem_cons_of_mem _ (heq ▸ hmem_e)
            exact two_le_ncard_neighborSet h01 h0w hw_ne
        have hBdeg0 : (D.B.neighborSet v₀).ncard ≤ 1 := by
          have := D.deg_add v₀; have := hdeg v₀; omega
        have hBdeg1 : (D.B.neighborSet v₁).ncard ≤ 1 := by
          have := D.deg_add v₁; have := hdeg v₁; omega
        have hBdeg2 : (D.B.neighborSet v₂).ncard ≤ 1 := by
          have := D.deg_add v₂; have := hdeg v₂; omega
        by_cases hr01 : D.B.Reachable v₀ v₁
        · have hnr12 : ¬ D.B.Reachable v₁ v₂ := fun hr12 =>
            not_both_reachable_of_deg_le_one D.hB_deg h01_ne h12_ne h02_ne
              hBdeg0 hBdeg1 hBdeg2 hr01.symm hr12
          have hwalk12 : ∃ W : D.R.Walk v₁ v₂, s(v₁, v₂) ∉ W.edges := by
            let W0 : D.R.Walk v₂ v₁ := (Walk.cons h2u p').append (Walk.cons h01 Walk.nil)
            refine ⟨W0.reverse, ?_⟩
            rw [Walk.edges_reverse, List.mem_reverse]
            simp only [W0, Walk.edges_append, Walk.edges_cons, Walk.edges_nil,
              List.mem_append, List.mem_cons, List.not_mem_nil, or_false]
            have h1 : s(v₁, v₂) ∉ s(v₂, u) :: p'.edges :=
              (List.nodup_cons.mp (List.nodup_cons.mp hedges_nodup).2).1
            have h2 : s(v₀, v₁) ≠ s(v₁, v₂) := fun h =>
              (List.nodup_cons.mp hedges_nodup).1 (h ▸ List.mem_cons_self)
            rintro (hmem | heq)
            · exact h1 (List.mem_cons.mpr hmem)
            · exact h2 heq.symm
          exact flip_edge_reduces_measure D h12 hwalk12 hBdeg1 hBdeg2 hnr12
        · have hwalk01 : ∃ W : D.R.Walk v₀ v₁, s(v₀, v₁) ∉ W.edges := by
            let W0 : D.R.Walk v₁ v₀ := Walk.cons h12 (Walk.cons h2u p')
            refine ⟨W0.reverse, ?_⟩
            rw [Walk.edges_reverse, List.mem_reverse]
            simpa [W0, Walk.edges_cons] using (List.nodup_cons.mp hedges_nodup).1
          exact flip_edge_reduces_measure D h01 hwalk01 hBdeg0 hBdeg1 hr01

private lemma hasLinearForestDecomposition_two_of_subcubic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hdeg : ∀ v, G.degree v ≤ 3) :
    HasLinearForestDecomposition G 2 := by
  classical
  let meas (D : DegTwoDecomp G) : ℕ :=
    Nat.card D.R.ConnectedComponent + Nat.card D.B.ConnectedComponent
  have hex : ∃ n : ℕ, ∃ D : DegTwoDecomp G, meas D = n := by
    obtain ⟨D⟩ := exists_degTwoDecomp G hdeg
    exact ⟨meas D, D, rfl⟩
  let n₀ := Nat.find hex
  obtain ⟨D, hD⟩ := Nat.find_spec hex
  have hmin : ∀ D' : DegTwoDecomp G, n₀ ≤ meas D' := fun D' =>
    Nat.find_min' hex ⟨D', rfl⟩
  have hR_acyc : D.R.IsAcyclic := by
    intro v c hc
    obtain ⟨D', hlt⟩ := cycle_gives_smaller_decomp hdeg D c hc
    have h1 : n₀ ≤ meas D' := hmin D'
    dsimp [meas, n₀] at hD h1
    omega
  have hB_acyc : D.B.IsAcyclic := by
    intro v c hc
    obtain ⟨D', hlt⟩ := cycle_gives_smaller_decomp hdeg D.swap c hc
    have h1 : n₀ ≤ meas D' := hmin D'
    dsimp [meas, n₀, DegTwoDecomp.swap] at hD h1 hlt
    omega
  refine ⟨fun i => if i = 0 then D.R else D.B, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact ⟨⟨hR_acyc, D.hR_deg⟩, D.hR_le⟩
    · exact ⟨⟨hB_acyc, D.hB_deg⟩, D.hB_le⟩
  · intro u v
    constructor
    · intro hG
      rcases D.hcov u v hG with hR | hB
      · refine ⟨0, by simpa using hR, ?_⟩
        intro j hj
        fin_cases j
        · rfl
        · exfalso; exact D.hdisj u v ⟨hR, by simpa using hj⟩
      · refine ⟨1, by simpa using hB, ?_⟩
        intro j hj
        fin_cases j
        · exfalso; exact D.hdisj u v ⟨by simpa using hj, hB⟩
        · rfl
    · rintro ⟨i, hi, _⟩
      fin_cases i
      · exact D.hR_le (by simpa using hi)
      · exact D.hB_le (by simpa using hi)

/- Part 4: Lower bound for nonempty cubic graphs -/

public lemma cubic_linearArboricity_eq_two [Nonempty V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 3) :
    linearArboricity G = 2 := by
  have h2 : HasLinearForestDecomposition G 2 :=
    hasLinearForestDecomposition_two_of_subcubic G (fun v => (hreg v).le)
  have hle : linearArboricity G ≤ 2 := Nat.sInf_le h2
  have hge : 2 ≤ linearArboricity G := by
    refine le_csInf ⟨2, h2⟩ ?_
    intro k hk
    obtain ⟨v₀⟩ := ‹Nonempty V›
    rcases k with _ | _ | k
    · exfalso
      obtain ⟨D, _, hpart⟩ := hk
      have hpos : 0 < (G.neighborFinset v₀).card := by
        rw [G.card_neighborFinset_eq_degree, hreg v₀]; omega
      obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
      rw [mem_neighborFinset] at hw
      obtain ⟨i, _⟩ := (hpart v₀ w).mp hw
      exact i.elim0
    · exfalso
      obtain ⟨D, hD, hpart⟩ := hk
      have heq_nb : G.neighborSet v₀ = (D 0).neighborSet v₀ := by
        ext w
        simp only [mem_neighborSet]
        constructor
        · intro hG
          obtain ⟨i, hi, _⟩ := (hpart v₀ w).mp hG
          have hi0 : i = 0 := Fin.eq_zero i
          exact hi0 ▸ hi
        · intro h0
          exact (hD 0).2 h0
      have h3 : (G.neighborSet v₀).ncard = 3 := by
        rw [ncard_neighborSet_eq_degree, hreg v₀]
      have hle2 : ((D 0).neighborSet v₀).ncard ≤ 2 := (hD 0).1.2 v₀
      rw [heq_nb] at h3
      omega
    · omega
  omega

end LinearArboricityCubicProof

