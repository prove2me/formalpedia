-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.meas_PhiE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T12:14:50.745083+00:00
-- url     : https://prove2.me/submissions/f35d60c1-11c7-473b-a381-82b1bdf1105c

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
import Theorems.hex_e3.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_continuous_pointNormSq_quotient
import Theorems.hex_0e.hex_a5.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_cont_wc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField MeasureTheory
open scoped InnerProductSpace ENNReal Pointwise
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)} {DF : ℕ} {P : Par X DF} (hI : IsSplit P I)
  (hP : Ext.PackingCount) (β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ)
variable {β} (hβ : β ∈ (YB hI hP P.q).Sec P.q)
include hβ
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution : Measurable (PhiE hI hP β) := by
  unfold PhiE
  refine Measurable.ennreal_tsum fun c => ?_
  refine Continuous.measurable ?_ |>.ennreal_ofReal
  exact (cont_wc c).mul ((continuous_pointNormSq_quotient hI hP hβ).comp
    ((wmap (IR I)).continuous.comp (continuous_id.sub continuous_const)))
end ReciprocityTheory.ChartRestriction.G.I2.Col
