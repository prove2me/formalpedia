-- Prove2me | solution 1 for MarkovScattering.orderSum_union_of_separated
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:17:50.157438+00:00
-- url     : https://prove2.me/submissions/e61cbc27-a5b9-4cf4-ab07-76623ef9b4ab

import Lean.Elab.Tactic.Omega
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Field.Defs
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.Finset.Dedup
import Mathlib.Data.Finset.Lattice.Lemmas
import Mathlib.Data.Finset.Union
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Permutation
import Definitions.hex_a3.hex_92.Def_MarkovScatteringPlanar_Components
import Definitions.hex_65.hex_11.Def_MarkovScatteringPlanar_GraphRecursion
import Definitions.hex_f6.hex_09.Def_MarkovScatteringPlanar_Interleavings
import Definitions.hex_d6.hex_11.Def_MarkovScatteringPlanar_Orderings
import Definitions.hex_27.hex_e1.Def_MarkovScatteringPlanar_Shuffle
import Theorems.hex_b7.hex_f7.Thm_MarkovScattering_sum_orders_interleavings
import Theorems.hex_2b.hex_a4.Thm_MarkovScattering_sum_shuffles_orderWeight

/-!
# The component deletion formula

For a finite set of vertices, `orderSum` sums over every ordering. The graph
lets us evaluate the same expression by deleting one vertex and multiplying
the answers for the connected components that remain. Only slack values on
subsets of the given vertices enter the theorem.
-/

namespace MarkovScattering

variable {V K : Type*} [DecidableEq V] [Field K]

private theorem AdditiveOn.empty {G : SimpleGraph V} {D : Finset V → K} {S : Finset V}
    (h : AdditiveOn G D S) : D ∅ = 0 := by
  have he : D ∅ = D ∅ + D ∅ := by
    simpa using h (A := ∅) (B := ∅) (by simp) ⟨by simp, by simp⟩
  exact add_left_cancel (show D ∅ + D ∅ = D ∅ + 0 by simpa only [add_zero] using he.symm)

omit [DecidableEq V] in
private theorem Separated.mono {G : SimpleGraph V} {A B U W : Finset V}
    (h : Separated G A B) (hU : U ⊆ A) (hW : W ⊆ B) : Separated G U W :=
  ⟨h.1.mono hU hW, fun _ hu _ hw => h.2 _ (hU hu) _ (hW hw)⟩

end MarkovScattering

set_option autoImplicit false

open MarkovScattering
open MarkovScattering
variable {V K : Type*} [DecidableEq V] [Field K]
theorem solution (G : SimpleGraph V) (D : Finset V → K) {A B : Finset V}
    (hsep : Separated G A B) (hadd : AdditiveOn G D (A ∪ B)) (hnz : NonzeroOn D (A ∪ B)) :
    orderSum D (A ∪ B) = orderSum D A * orderSum D B := by
  unfold orderSum
  rw [sum_orders_interleavings _ _ _ hsep.1, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u hu
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro v hv
  have hU := ((mem_orders A u).mp hu).2
  have hV := ((mem_orders B v).mp hv).2
  apply sum_shuffles_orderWeight D u v hadd.empty
  · simpa only [hU, hV] using hsep.1
  · intro P hP Q hQ
    rw [hU] at hP
    rw [hV] at hQ
    exact hadd (Finset.union_subset_union hP hQ) (hsep.mono hP hQ)
  · intro P hP Q hQ
    rw [hU] at hP
    rw [hV] at hQ
    exact hnz (Finset.union_subset_union hP hQ)
