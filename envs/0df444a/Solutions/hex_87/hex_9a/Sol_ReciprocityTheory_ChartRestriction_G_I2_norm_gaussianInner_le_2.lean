-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.norm_gaussianInner_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T09:38:22.403977+00:00
-- url     : https://prove2.me/submissions/5ca0a62b-db00-4962-95a9-aca6b4471d97

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Theorems.hex_4f.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_I2_paW_pos
import Theorems.hex_e3.hex_b8.Thm_ReciprocityTheory_ChartRestriction_G_I2_gaussianInner_integrable_norm
import Theorems.hex_24.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_I2_gaussianInner_self
import Theorems.hex_f1.hex_8b.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_cs_real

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
theorem _root_.solution {q c : ℕ} (hq : 1 ≤ q) {F G : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c)
    (hG : G ∈ paPoly c) : ‖paIP q F G‖ ≤ paN q F * paN q G := by
  have hA : (paIP q F F).re = ∫ v, ‖F v‖ * ‖F v‖ * paW q v := by
    rw [gaussianInner_self, Complex.ofReal_re]; congr 1; funext v; ring
  have hB : (paIP q G G).re = ∫ v, ‖G v‖ * ‖G v‖ * paW q v := by
    rw [gaussianInner_self, Complex.ofReal_re]; congr 1; funext v; ring
  have h1 : ‖paIP q F G‖ ≤ ∫ v, ‖F v‖ * ‖G v‖ * paW q v := by
    unfold paIP
    refine (norm_integral_le_integral_norm _).trans (le_of_eq ?_)
    congr 1; funext v
    simp only [norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (paW_pos q v).le]
  refine h1.trans ?_
  unfold paN
  rw [hA, hB]
  refine pa_cs_real (integral_nonneg fun v => by have := paW_pos q v; positivity)
    (integral_nonneg fun v => by have := paW_pos q v; positivity)
    (integral_nonneg fun v => by have := paW_pos q v; positivity) fun t ht => ?_
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((gaussianInner_integrable_norm hq hF hF).const_mul _) (gaussianInner_integrable_norm hq hG hG)]
  refine integral_mono ((gaussianInner_integrable_norm hq hF hG).const_mul _)
    (((gaussianInner_integrable_norm hq hF hF).const_mul _).add (gaussianInner_integrable_norm hq hG hG)) fun v => ?_
  have := (paW_pos q v).le
  have h2 : 0 ≤ (t * ‖F v‖ - ‖G v‖) ^ 2 * paW q v := by positivity
  simp only
  nlinarith
end ReciprocityTheory.ChartRestriction.G.I2
