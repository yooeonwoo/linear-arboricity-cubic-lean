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
public import LinearArboricityCubic.Proof

@[expose] public section

namespace LinearArboricityConjecture

/--
**Cubic graphs have linear arboricity two** (Akiyama–Exoo–Harary 1981).

The edges of every nonempty `3`-regular graph can be partitioned into two linear forests, and one
linear forest is not enough.
-/
theorem linear_arboricity_conjecture.variants.cubic {V : Type} [Fintype V] [Nonempty V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hreg : ∀ v, G.degree v = 3) :
    linearArboricity G = 2 :=
  LinearArboricityCubicProof.cubic_linearArboricity_eq_two G hreg

end LinearArboricityConjecture
