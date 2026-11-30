-- Prove2me | solution 1 for UpperTheory.Esk.UnipotentTruncatedIntegral.abs_im_div_norm_sq_half_plane_point
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T00:27:32.317619+00:00
-- url     : https://prove2.me/submissions/0f6c29ef-2aa1-490e-ae29-095d3c09e667

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_58.hex_1a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DiagonalTruncatedIntegral
import Theorems.hex_8d.hex_1d.Thm_UpperTheory_Esk_UnipotentTruncatedIntegral_pt_normsq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.UnipotentTruncatedIntegral
open UpperTheory.Esk
namespace UpperTheory.Esk.UnipotentTruncatedIntegral
theorem _root_.solution (x y : ℝ) (hy : y ≠ 0) : |y| / ‖(pt x y hy).1‖ ^ 2 = (|y| * (1 + x ^ 2))⁻¹ := by
  rw [pt_normsq, ← sq_abs y]
  have : |y| ≠ 0 := abs_ne_zero.2 hy
  have : (1 + x ^ 2) ≠ 0 := by positivity
  field_simp
end UpperTheory.Esk.UnipotentTruncatedIntegral
