-- Prove2me | solution 1 for LeastSquares.smul_ratio_empiricalNorm_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T13:09:48.96908+00:00
-- url     : https://prove2.me/submissions/95088d56-ceb3-4956-88cb-9d1d9238e3ec

import Definitions.hex_5b.hex_bd.Def_SLT_LeastSquares_Defs
import Definitions.hex_e6.hex_31.Def_SLT_LeastSquares_Localization
import Theorems.hex_8d.hex_63.Thm_LeastSquares_ratio_nonneg
import Theorems.hex_ed.hex_c5.Thm_LeastSquares_empiricalNorm_smul_of_nonneg

set_option autoImplicit false
open MeasureTheory Finset BigOperators Real GaussianMeasure
open LeastSquares
variable {n : ℕ} {X : Type*}
namespace LeastSquares
theorem _root_.solution {f : Fin n → ℝ} {δ t : ℝ}
    (hδ : 0 < δ) (ht : 0 < t)
    (hf : empiricalNorm n f ≤ t) :
    empiricalNorm n ((δ / t) • f) ≤ δ := by
  rw [empiricalNorm_smul_of_nonneg (ratio_nonneg hδ ht)]
  calc (δ / t) * empiricalNorm n f
      ≤ (δ / t) * t := by apply mul_le_mul_of_nonneg_left hf (ratio_nonneg hδ ht)
    _ = δ := div_mul_cancel₀ δ (ne_of_gt ht)
end LeastSquares
