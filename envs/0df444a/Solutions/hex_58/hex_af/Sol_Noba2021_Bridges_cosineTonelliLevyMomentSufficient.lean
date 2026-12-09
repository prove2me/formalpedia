-- Prove2me | solution 1 for Noba2021.Bridges.cosineTonelliLevyMomentSufficient
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T13:53:45.636994+00:00
-- url     : https://prove2.me/submissions/2e71bbfb-9bfb-4f86-aa46-ae0f0defe79d

import Definitions.hex_3a.hex_2b.Def_LeanLevy_Levy_LevyMeasure
import Theorems.hex_51.hex_e1.Thm_Noba2021_Bridges_levyMeasureSigmaFinite
import Theorems.hex_c1.hex_95.Thm_Noba2021_Bridges_cosineSecondOrderBound
import Theorems.hex_c8.hex_9d.Thm_Noba2021_Bridges_cosineMomentUpper
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution (μ : Measure ℝ) (hν : IsLevyMeasure μ)
    (hbig : (∫⁻ z in {z : ℝ | 1 ≤ |z|}, ENNReal.ofReal |z| ∂μ) < ⊤) :
    (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, ENNReal.ofReal ((1-Real.cos (t*z))/t^2) ∂μ) < ⊤ := by
  letI : SigmaFinite μ := Noba2021.Bridges.levyMeasureSigmaFinite μ hν
  let f (t z : ℝ) := ENNReal.ofReal ((1-Real.cos (t*z))/t^2)
  have hf : Measurable (Function.uncurry f) := by
    unfold Function.uncurry f
    fun_prop
  let S := {z : ℝ | 1 ≤ |z|}
  have hSm : MeasurableSet S := measurableSet_le measurable_const measurable_abs
  have he : (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, f t z ∂μ) =
      ∫⁻ z, ∫⁻ t in Ioc (0:ℝ) 1, f t z ∂volume ∂μ :=
    lintegral_lintegral_swap (μ:= volume.restrict (Ioc 0 1)) (ν:=μ) hf.aemeasurable
  change (∫⁻ t in Ioc (0:ℝ) 1, ∫⁻ z, f t z ∂μ) < ⊤
  rw [he, ← Measure.restrict_univ (μ:=μ),
    ← union_compl_self S, Measure.restrict_union disjoint_compl_right hSm.compl,lintegral_add_measure]
  apply ENNReal.add_lt_top.mpr
  constructor
  · have hh :
        (∫⁻ z in S, ∫⁻ t in Ioc (0:ℝ) 1, f t z ∂volume ∂μ) ≤
          ∫⁻ z in S, ENNReal.ofReal ((5/2) * |z|) ∂μ :=
      lintegral_mono Noba2021.Bridges.cosineMomentUpper
    apply hh.trans_lt
    simp_rw [ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5/2)]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hbig
  · have hh :
        (∫⁻ z in Sᶜ, ∫⁻ t in Ioc (0:ℝ) 1, f t z ∂volume ∂μ) ≤
          ∫⁻ z in Sᶜ, ENNReal.ofReal (min 1 (z^2)) ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem hSm.compl] with z hz
      have hz1 : |z| < 1 := lt_of_not_ge hz
      have hz2 : z^2 ≤ 1 := by have hk := abs_lt.mp hz1; nlinarith
      rw [min_eq_right hz2]
      calc
        _ ≤ ∫⁻ _ in Ioc (0:ℝ) 1, ENNReal.ofReal (z^2) := by
          apply lintegral_mono_ae
          filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
          apply ENNReal.ofReal_le_ofReal
          rw [div_le_iff₀ (sq_pos_of_pos ht.1)]
          nlinarith [(Noba2021.Bridges.cosineSecondOrderBound (t*z)).2.1]
        _ = _ := by rw [lintegral_const, Measure.restrict_apply_univ, Real.volume_Ioc]; norm_num
    exact (hh.trans (lintegral_mono' Measure.restrict_le_self le_rfl)).trans_lt hν.2
