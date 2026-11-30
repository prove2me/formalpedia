-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.gaussianInner_integrable
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:26:07.995203+00:00
-- url     : https://prove2.me/submissions/87a9d1e5-d6a1-47b8-b269-f891d83a0f35

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Theorems.hex_72.hex_80.Thm_ReciprocityTheory_ChartRestriction_G_I2_paPoly_continuous
import Theorems.hex_4f.hex_6d.Thm_ReciprocityTheory_ChartRestriction_G_I2_paW_pos
import Theorems.hex_ee.hex_bd.Thm_ReciprocityTheory_ChartRestriction_G_I2_paW_continuous
import Theorems.hex_78.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_integrable_of_le
import Theorems.hex_de.hex_59.Thm_ReciprocityTheory_ChartRestriction_G_I2_pa_bound2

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
    (hG : G ∈ paPoly c) :
    Integrable (fun v => F v * (starRingEnd ℂ) (G v) * (paW q v : ℂ)) := by
  obtain ⟨C, hC, h⟩ := pa_bound2 hq hF hG
  have hb : 0 < (q : ℝ) * Real.pi := by
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq
    positivity
  refine pa_integrable_of_le (by
    have := paPoly_continuous hF; have := paPoly_continuous hG; have := paW_continuous (ι := ι) q
    fun_prop) (2 * c) hb hC (fun v => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (paW_pos q v).le]
  simpa [neg_mul] using h v
end ReciprocityTheory.ChartRestriction.G.I2
