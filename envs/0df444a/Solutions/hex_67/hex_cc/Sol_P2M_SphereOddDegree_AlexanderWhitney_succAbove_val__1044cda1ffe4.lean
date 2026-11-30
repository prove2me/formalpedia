-- Prove2me | solution 1 for P2M_SphereOddDegree_AlexanderWhitney_succAbove_val__1044cda1ffe4
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T19:03:42.846117+00:00
-- url     : https://prove2.me/submissions/75598473-315c-4d08-a6e5-2db71380961a

import Definitions.hex_78.hex_8a.Def_NRR_OddSphereDegree_AlgebraicTopology_AlexanderWhitneyFaceMaps
import Definitions.hex_9e.hex_91.Def_NRR_OddSphereDegree_AlgebraicTopology_CupProduct
import Mathlib.Tactic


set_option autoImplicit true
open CategoryTheory MonoidalCategory AlgebraicTopology Simplicial SimplexCategory
open SphereOddDegree SphereOddDegree.AlexanderWhitney
theorem _root_.solution (n : ℕ) (k : Fin (n + 1)) (i : Fin n) :
    (k.succAbove i : ℕ) = if i.val < k.val then i.val else i.val + 1  := by
  unfold Fin.succAbove
  split
  · rename_i h
    rw [Fin.lt_def] at h
    simp only [Fin.val_castSucc] at h ⊢
    rw [if_pos h]
  · rename_i h
    rw [Fin.lt_def] at h
    simp only [Fin.val_castSucc, Fin.val_succ] at h ⊢
    rw [if_neg h]



