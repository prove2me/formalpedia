-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.gaussianInner_add_left
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T06:52:43.196085+00:00
-- url     : https://prove2.me/submissions/56131a5b-7d10-4e91-b069-2603d8b0d72c

import Definitions.hex_d7.hex_66.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GCauchyStatement
import Definitions.hex_37.hex_f7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_GaussianTailBound
import Definitions.hex_ad.hex_9c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_CardSupportLeAndSumTwoPowLe
import Definitions.hex_f3.hex_c6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_IntegrableNormPowMulExpNegMulNormSq
import Definitions.hex_b7.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_PropAA
import Theorems.hex_6a.hex_dc.Thm_ReciprocityTheory_ChartRestriction_G_I2_gaussianInner_integrable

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
theorem _root_.solution {q c : ℕ} (hq : 1 ≤ q) {F G H : EuclideanSpace ℂ ι → ℂ} (hF : F ∈ paPoly c)
    (hG : G ∈ paPoly c) (hH : H ∈ paPoly c) : paIP q (F + G) H = paIP q F H + paIP q G H := by
  unfold paIP
  rw [← integral_add (gaussianInner_integrable hq hF hH) (gaussianInner_integrable hq hG hH)]
  congr 1; funext v; simp only [Pi.add_apply]; ring
end ReciprocityTheory.ChartRestriction.G.I2
