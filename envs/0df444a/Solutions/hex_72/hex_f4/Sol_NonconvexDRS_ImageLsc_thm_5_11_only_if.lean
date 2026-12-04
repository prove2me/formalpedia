-- Prove2me | solution 1 for NonconvexDRS.ImageLsc.thm_5_11_only_if
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-03T17:29:25.034202+00:00
-- url     : https://prove2.me/submissions/3437ecef-72e1-4eaf-b11b-f6407f95038d

import Mathlib
import Definitions.hex_46.hex_d0.Def_NonconvexDRS_ImageLsc_Setting
import Theorems.hex_ba.hex_44.Thm_NonconvexDRS_ImageLsc_theorem_5_11
namespace NonconvexDRS.ImageLsc

theorem _root_.solution {n p : ℕ} (g : EuclideanSpace ℝ (Fin n) → EReal)
    (hbot : ∀ z, g z ≠ ⊥) (hlsc : LowerSemicontinuous g)
    (B : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin p))
    (hBg : ∀ sbar ∈ B '' dom g, LowerSemicontinuousAt (NonconvexDRS.ADMM.imageFn B g) sbar) :
    ∀ zbar ∈ dom g, Cond55 g B zbar := by
  first
  | exact (((NonconvexDRS.ImageLsc.theorem_5_11 g (fun z => (hbot z)) hlsc B)).mp hBg)
  | (intros; exact (((NonconvexDRS.ImageLsc.theorem_5_11 g (fun z => (hbot z)) hlsc B)).mp hBg))
  | (apply NonconvexDRS.ImageLsc.theorem_5_11 <;> first | assumption | infer_instance)

end NonconvexDRS.ImageLsc
