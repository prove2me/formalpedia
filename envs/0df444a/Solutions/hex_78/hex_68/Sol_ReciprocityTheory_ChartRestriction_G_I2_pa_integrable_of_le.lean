-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.pa_integrable_of_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T05:58:06.968408+00:00
-- url     : https://prove2.me/submissions/735b61e8-7f58-4d44-8e1d-2f96f10fd557

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Theorems.hex_de.hex_cc.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_gauss_integrable
import Theorems.hex_33.hex_5b.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_pow_gauss_le

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex
noncomputable section
variable {ι : Type} [Fintype ι]
open Classical
namespace ReciprocityTheory.ChartRestriction.G.I2
theorem _root_.solution {E' : Type*} [NormedAddCommGroup E'] {f : EuclideanSpace ℂ ι → E'}
    (hf : Continuous f) (n : ℕ) {b C : ℝ} (hb : 0 < b) (hC : 0 ≤ C)
    (h : ∀ v, ‖f v‖ ≤ C * ((1 + ‖v‖) ^ n * Real.exp (-b * ‖v‖ ^ 2))) : Integrable f := by
  refine ((pa_gauss_integrable (ι := ι) (half_pos hb)).const_mul
    (C * (2 ^ n * (2 + n.factorial * (2 / b) ^ n)))).mono' hf.aestronglyMeasurable
    (Filter.Eventually.of_forall fun v => ?_)
  refine (h v).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (pa_pow_gauss_le n hb (norm_nonneg v)) hC
end ReciprocityTheory.ChartRestriction.G.I2
