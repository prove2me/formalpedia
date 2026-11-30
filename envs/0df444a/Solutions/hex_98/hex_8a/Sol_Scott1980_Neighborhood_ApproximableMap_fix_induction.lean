-- Prove2me | solution 1 for Scott1980.Neighborhood.ApproximableMap.fix_induction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T16:03:23.811133+00:00
-- url     : https://prove2.me/submissions/d4262d3a-d8f2-4aaa-8e39-9f8c1a65ac8a

import Definitions.hex_b8.hex_6a.Def_Scott1980_Neighborhood_Theorem41
import Definitions.hex_5f.hex_c5.Def_Scott1980_Neighborhood_ApproximableExercises
import Definitions.hex_32.hex_0a.Def_Scott1980_Neighborhood_Exercise408
import Theorems.hex_7d.hex_3f.Thm_Scott1980_Neighborhood_ApproximableMap_iterElem_succ
import Theorems.hex_33.hex_23.Thm_Scott1980_Neighborhood_ApproximableMap_iterElem_zero
import Theorems.hex_2a.hex_e7.Thm_Scott1980_Neighborhood_ApproximableMap_fixElement_eq_supChain

set_option autoImplicit true
open Scott1980 Scott1980.Neighborhood
open NeighborhoodSystem ApproximableMap
variable {α : Type*} {V : NeighborhoodSystem α}
open Scott1980.Neighborhood.ApproximableMap
namespace Scott1980.Neighborhood.ApproximableMap
theorem _root_.solution (f : ApproximableMap V V) (P : V.Element → Prop)
    (hbot : P V.bot)
    (hstep : ∀ x, P x → P (f.toElementMap x))
    (hsup : ∀ (s : ℕ → V.Element) (hmono : Monotone s), (∀ n, P (s n)) → P (supChain s hmono)) :
    P f.fixElement := by
  have hmono : Monotone f.iterElem := iterElem_monotone f
  have hP : ∀ n, P (f.iterElem n) := by
    intro n
    induction n with
    | zero => rw [iterElem_zero]; exact hbot
    | succ k ih => rw [iterElem_succ]; exact hstep _ ih
  rw [fixElement_eq_supChain f]
  exact hsup f.iterElem hmono hP
end Scott1980.Neighborhood.ApproximableMap
