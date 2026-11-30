-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.paN_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:14:09.581055+00:00
-- url     : https://prove2.me/submissions/f631fde7-6503-46c2-9795-00ab78d52ef2

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Theorems.hex_72.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_I2_paPoly_continuous
import Theorems.hex_4f.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_I2_paW_pos
import Theorems.hex_ee.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_I2_paW_continuous
import Theorems.hex_e3.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_I2_gaussianInner_integrable_norm
import Theorems.hex_24.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_I2_gaussianInner_self
import Theorems.hex_d2.hex_15.Thm_ReciprocityTheory_ChartRestriction_G_I2_gaussianInner_self_re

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
theorem _root_.solution {q c : ℕ} (hq : 1 ≤ q) {F : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c)
    (h0 : paN q F = 0) : F = 0 := by
  obtain ⟨-, hre⟩ := gaussianInner_self_re q F
  have hz : (paIP q F F).re = 0 := by
    unfold paN at h0
    have := Real.sqrt_eq_zero'.mp h0
    linarith
  rw [gaussianInner_self, Complex.ofReal_re] at hz
  have hi : Integrable (fun v => ‖F v‖ ^ 2 * paW q v) := by
    have := gaussianInner_integrable_norm hq hF hF
    refine this.congr (Filter.Eventually.of_forall fun v => ?_)
    simp only; ring
  have hc : Continuous (fun v => ‖F v‖ ^ 2 * paW q v) := by
    have := paPoly_continuous hF; have := paW_continuous (ι := ι) q; fun_prop
  have hae := (integral_eq_zero_iff_of_nonneg (fun v => by have := paW_pos q v; positivity) hi).1 hz
  have heq := (Continuous.ae_eq_iff_eq volume hc continuous_const).1 hae
  funext v
  have := congrFun heq v
  simp only [Pi.zero_apply] at this ⊢
  have hw := paW_pos q v
  have : ‖F v‖ ^ 2 = 0 := by
    rcases mul_eq_zero.mp this with h | h
    · exact h
    · linarith
  exact norm_eq_zero.mp ((pow_eq_zero_iff two_ne_zero).mp this)
end ReciprocityTheory.ChartRestriction.G.I2
