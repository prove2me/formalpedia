-- Prove2me | solution 1 for NonconvexDRS.ImageLsc.rhs_5_5
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:41:30.407574+00:00
-- url     : https://prove2.me/submissions/824e8f71-60ea-4a54-b9c4-7f0588af9268

import Mathlib
import Definitions.hex_46.hex_d0.Def_NonconvexDRS_ImageLsc_Setting

theorem solution {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → EReal)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (zbar : EuclideanSpace ℝ (Fin n)) :
    (⨅ (d : EuclideanSpace ℝ (Fin n)) (_ : B d = 0), g (zbar + d)) = NonconvexDRS.ADMM.imageFn B g (B zbar) := by
  unfold NonconvexDRS.ADMM.imageFn
  apply le_antisymm
  · refine le_iInf₂ fun x hx => ?_
    refine iInf₂_le_of_le (x - zbar) (by rw [map_sub, hx, sub_self]) ?_
    rw [add_comm, sub_add_cancel]
  · refine le_iInf₂ fun d hd => ?_
    exact iInf₂_le (zbar + d) (by rw [map_add, hd, add_zero])
