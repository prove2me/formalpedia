-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.l2_colS_le_four_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T12:20:27.100151+00:00
-- url     : https://prove2.me/submissions/11dfa859-8b18-4dd7-9a9f-cbb3cb84f916

import Definitions.hex_63.hex_71.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ThresholdGeDimension
import Definitions.hex_d4.hex_b9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_ContinuousPointNormSqQuotient
import Theorems.hex_e3.hex_e1.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_continuous_pointNormSq_quotient
import Theorems.hex_78.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_meas_PhiE
import Theorems.hex_8f.hex_1c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_avg_eq
import Theorems.hex_c5.hex_14.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_AE_le_two
import Theorems.hex_d2.hex_46.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_ptwise
import Theorems.hex_86.hex_2b.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_Hf_self_re
import Theorems.hex_4a.hex_42.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_diff_sP
import Theorems.hex_8b.hex_37.Thm_ReciprocityTheory_ChartRestriction_G_I2_l2_norm_fundamental_domain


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
  (hP : Ext.PackingCount) (hA : Ext.GaussianTailBound) {β : EuclideanSpace ℂ (Fin (gB (IR I))) → ℂ}
  (hβ : β ∈ (YB hI hP P.q).Sec P.q) {B : ℝ} (hB0 : 0 ≤ B)
  (hB : ∀ t, ‖β t‖ ^ 2 * Real.exp (-(P.q * Real.pi) * ‖t‖ ^ 2) ≤ B ^ 2)
include hI hP hA hβ hB0 hB
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution : X.l2 P.q (colS X I P.q β) ≤ 4 * (YB hI hP P.q).l2 P.q β := by
  set D := ZSpan.fundamentalDomain X.b with hD
  set DB := ZSpan.fundamentalDomain (YB hI hP P.q).b with hDB
  have hm0 : volume D ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero X.b
  have hmt : volume D ≠ ∞ := (ZSpan.fundamentalDomain_isBounded X.b).measure_lt_top.ne
  have hn0 : volume DB ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero (YB hI hP P.q).b
  have hnt : volume DB ≠ ∞ := (ZSpan.fundamentalDomain_isBounded (YB hI hP P.q).b).measure_lt_top.ne
  set f : Vsp X.dim → ℝ := fun x => ‖sP X I P.q β x‖ ^ 2 * Real.exp (-(P.q * Real.pi) * ‖x‖ ^ 2) with hf
  have hcont : Continuous f :=
    ((diff_sP hI hP hA hB0 hB hβ.1).continuous.norm.pow 2).mul
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2)))
  have hf0 : ∀ x, 0 ≤ f x := fun x => by positivity
  have hl2 : X.l2 P.q (colS X I P.q β) = ⨍ x in D, f x := by
    rw [l2_norm_fundamental_domain]
    congr 1; funext x
    simp only [PT.ptN2, colS, HC, Fin.sum_univ_one, Hf_self_re, hf]
  set hfun : EuclideanSpace ℂ (Fin (gB (IR I))) → ℝ := (YB hI hP P.q).ptN2 P.q β with hhfun
  have hc2 : Continuous hfun := continuous_pointNormSq_quotient hI hP hβ
  have hh0 : ∀ t, 0 ≤ hfun t := fun t => by simp only [hhfun, GT.ptN2]; positivity
  have hYl2 : (YB hI hP P.q).l2 P.q β = ⨍ t in DB, hfun t := rfl
  rw [hl2, hYl2, setAverage_eq, setAverage_eq, smul_eq_mul, smul_eq_mul,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hf0) hcont.aestronglyMeasurable,
    integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hh0) hc2.aestronglyMeasurable,
    measureReal_def, measureReal_def]
  set a := ∫⁻ x in D, ENNReal.ofReal (f x)
  set h := ∫⁻ t in DB, ENNReal.ofReal (hfun t)
  set m := volume D
  set n := volume DB
  have ha : a ≤ 2 * ∫⁻ x in D, PhiE hI hP β x := by
    refine (lintegral_mono fun x => ptwise hI hP hA hβ hB0 hB x).trans (le_of_eq ?_)
    exact lintegral_const_mul 2 (meas_PhiE hI hP hβ)
  have hα : ∫⁻ x in D, AE X I P.q x ≤ 2 * m := by
    refine (lintegral_mono fun x => AE_le_two hI hP hA hβ hB0 hB x).trans (le_of_eq ?_)
    rw [lintegral_const, Measure.restrict_apply_univ]
  have hh : h ≤ ENNReal.ofReal (B ^ 2) * n := by
    refine (lintegral_mono fun t => ENNReal.ofReal_le_ofReal (hB t)).trans (le_of_eq ?_)
    rw [lintegral_const, Measure.restrict_apply_univ]
  have hht : h ≠ ∞ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hnt) hh
  have havg := avg_eq hI hP hβ
  have key : a * n ≤ 4 * m * h := by
    calc a * n ≤ (2 * ∫⁻ x in D, PhiE hI hP β x) * n := by gcongr
      _ = 2 * ((∫⁻ x in D, AE X I P.q x) * h) := by rw [mul_assoc, havg]
      _ ≤ 2 * ((2 * m) * h) := by gcongr
      _ = 4 * m * h := by ring
  have hRt : 4 * m * h ≠ ∞ := ENNReal.mul_ne_top (ENNReal.mul_ne_top (by norm_num) hmt) hht
  have keyR : a.toReal * n.toReal ≤ 4 * m.toReal * h.toReal := by
    have := ENNReal.toReal_mono hRt key
    simpa [ENNReal.toReal_mul] using this
  have hmR : 0 < m.toReal := ENNReal.toReal_pos hm0 hmt
  have hnR : 0 < n.toReal := ENNReal.toReal_pos hn0 hnt
  calc m.toReal⁻¹ * a.toReal = (a.toReal * n.toReal) / (m.toReal * n.toReal) := by
        field_simp
    _ ≤ (4 * m.toReal * h.toReal) / (m.toReal * n.toReal) :=
        div_le_div_of_nonneg_right keyR (by positivity)
    _ = 4 * (n.toReal⁻¹ * h.toReal) := by field_simp
end ReciprocityTheory.ChartRestriction.G.I2.Col
