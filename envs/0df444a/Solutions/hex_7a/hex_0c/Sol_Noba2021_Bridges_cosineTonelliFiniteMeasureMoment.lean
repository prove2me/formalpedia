-- Prove2me | solution 1 for Noba2021.Bridges.cosineTonelliFiniteMeasureMoment
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:57:17.402645+00:00
-- url     : https://prove2.me/submissions/3f742640-7b1c-4020-9205-d2f068716fa6

import Theorems.hex_b0.hex_6b.Thm_Noba2021_Bridges_cosineTonelliImpliesLargeMoment
import Theorems.hex_c8.hex_9d.Thm_Noba2021_Bridges_cosineMomentUpper
import Mathlib
open MeasureTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Integrable (fun z : ℝ => |z|) μ ↔
      (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ) < ⊤ := by
  let f (t z : ℝ) := ENNReal.ofReal ((1-Real.cos (t*z))/t^2)
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    fun_prop
  constructor
  · intro hm
    have hh : (∫⁻ z, ENNReal.ofReal |z| ∂μ) < ⊤ :=
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mp hm.2
    have ht : (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, f t z ∂μ) =
        ∫⁻ z, ∫⁻ t in Ioc (0:ℝ) 1, f t z ∂volume ∂μ :=
      lintegral_lintegral_swap (μ:= volume.restrict (Ioc 0 1)) (ν:=μ) hf.aemeasurable
    change (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, f t z ∂μ) < ⊤
    rw [ht]
    apply lt_of_le_of_lt (lintegral_mono Noba2021.Bridges.cosineMomentUpper)
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5/2)]
    rw [lintegral_const_mul _ (show Measurable (fun z : ℝ => ENNReal.ofReal |z|) from ENNReal.measurable_ofReal.comp measurable_abs)]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hh
  · intro hh
    let S := {z : ℝ | 1 ≤ |z|}
    have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_abs
    have ha := Noba2021.Bridges.cosineTonelliImpliesLargeMoment μ hh
    have hs : IntegrableOn (fun z : ℝ => |z|) S μ :=
      ⟨measurable_abs.aestronglyMeasurable,
        (hasFiniteIntegral_iff_ofReal (Eventually.of_forall abs_nonneg)).mpr ha⟩
    have ht : IntegrableOn (fun z : ℝ => |z|) Sᶜ μ := by
      refine (integrable_const (1:ℝ)).mono' measurable_abs.aestronglyMeasurable ?_
      filter_upwards [ae_restrict_mem hSm.compl] with z hz
      have hzn : ¬ 1 ≤ |z| := hz
      simpa using (lt_of_not_ge hzn).le
    rw [← integrableOn_univ, ← union_compl_self S, integrableOn_union]
    exact ⟨hs,ht⟩
