-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.avg_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:18:40.051768+00:00
-- url     : https://prove2.me/submissions/79afce69-aea6-4708-bcfd-91a4103ae12d

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
import Theorems.hex_e2.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_cont_jj
import Theorems.hex_81.hex_7a.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_PhiE_periodic
import Theorems.hex_78.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_meas_PhiE
import Theorems.hex_79.hex_e0.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_meas_AE
import Theorems.hex_c2.hex_d0.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_int_PhiE_jj
import Theorems.hex_4c.hex_98.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_lint_fd_shift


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
theorem _root_.solution :
    (∫⁻ v in ZSpan.fundamentalDomain X.b, PhiE hI hP β v) *
        volume (ZSpan.fundamentalDomain (YB hI hP P.q).b) =
      (∫⁻ v in ZSpan.fundamentalDomain X.b, AE X I P.q v) *
        ∫⁻ t in ZSpan.fundamentalDomain (YB hI hP P.q).b, ENNReal.ofReal ((YB hI hP P.q).ptN2 P.q β t) := by
  have hmP := meas_PhiE hI hP hβ
  have hmeas : Measurable (Function.uncurry fun (v : Vsp X.dim)
      (t : EuclideanSpace ℂ (Fin (gB (IR I)))) => PhiE hI hP β (v + jj (IR I) t)) :=
    hmP.comp (continuous_fst.add ((cont_jj _).comp continuous_snd)).measurable
  have hswap := lintegral_lintegral_swap (μ := volume.restrict (ZSpan.fundamentalDomain X.b))
    (ν := volume.restrict (ZSpan.fundamentalDomain (YB hI hP P.q).b)) hmeas.aemeasurable
  simp only [int_PhiE_jj hI hP hβ] at hswap
  have hT : ∀ t, ∫⁻ v in ZSpan.fundamentalDomain X.b, PhiE hI hP β (v + jj (IR I) t) =
      ∫⁻ v in ZSpan.fundamentalDomain X.b, PhiE hI hP β v :=
    fun t => lint_fd_shift X.b _ (fun γ hγ x => PhiE_periodic hI hP hβ γ hγ x) _
  simp only [hT, lintegral_const, Measure.restrict_apply_univ] at hswap
  rw [← hswap, lintegral_mul_const _ (meas_AE (P := P))]
end ReciprocityTheory.ChartRestriction.G.I2.Col
