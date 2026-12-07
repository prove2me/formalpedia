-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_slope_splits_at_one
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T10:29:08.140948+00:00
-- url     : https://prove2.me/submissions/52284664-bb12-484a-b8b3-262e9f90261e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_d3.hex_68.Thm_Kyprianou_Ch10_Grey_branching_jump_secants_at_zero
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.MeasureTheory.Integral.DominatedConvergence

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

private theorem small_envelope (T : Mechanism.Parameters) :
    IntegrableOn (fun z : Time => (z : ℝ)^2) (Iio 1) T.jumps := by
  have hmeas : Measurable (fun z : Time => (z : ℝ)^2) := by fun_prop
  have hnn : 0 ≤ᵐ[T.jumps.restrict (Iio 1)] (fun z : Time => (z : ℝ)^2) :=
    Eventually.of_forall fun _ => sq_nonneg _
  apply (lintegral_ofReal_ne_top_iff_integrable hmeas.aestronglyMeasurable hnn).mp
  have hle : (∫⁻ z in Iio (1 : Time), ENNReal.ofReal ((z : ℝ)^2) ∂T.jumps) ≤
      (∫⁻ z : Time, min (1 : Mass) ((z : Mass)^2) ∂T.jumps) := calc
    _ = ∫⁻ z in Iio (1 : Time), min (1 : Mass) ((z : Mass)^2) ∂T.jumps := by
      apply setLIntegral_congr_fun measurableSet_Iio
      intro z hz
      have hh : (z : Mass) ≤ 1 := by exact_mod_cast (show z ≤ 1 from le_of_lt hz)
      have hsq : (z : Mass)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (zero_le : 0 ≤ (z : Mass)) hh 2
      simp [min_eq_right hsq,ENNReal.ofReal_pow]
    _ ≤ _ := lintegral_mono' Measure.restrict_le_self le_rfl
  exact ne_top_of_le_ne_top T.second_order_integrable.ne hle

private theorem parameter_tends_to_zero :
    Tendsto (fun θ : Time => (θ : ℝ)) (nhdsWithin (0 : Time) (Ioi 0)) (nhds (0 : ℝ)) := by
  simpa only [NNReal.coe_zero] using
    (NNReal.continuous_coe.continuousAt (x := (0 : Time))).tendsto.mono_left nhdsWithin_le_nhds

/-- Split the real secant at parameter zero into the polynomial terms,
a vanishing compensated small-jump contribution, and the negative
of a nonnegative normalized large-jump integral. -/
theorem solution (T : Mechanism.Parameters) :
    (∀ θ : Time, 0 < θ →
      (Mechanism.psi T θ - Mechanism.psi T 0) / (θ : ℝ) =
        -T.drift + (T.gaussianVariance : ℝ) * (θ : ℝ) / 2 +
          (∫ z in Iio (1 : Time), Mechanism.jumpIntegrand θ z / (θ : ℝ) ∂T.jumps) -
          (∫ z in Ici (1 : Time), (1 - Real.exp (-((θ : ℝ)*(z : ℝ))))/(θ : ℝ) ∂T.jumps)) ∧
    Tendsto
      (fun θ : Time => ∫ z in Iio (1 : Time), Mechanism.jumpIntegrand θ z / (θ : ℝ) ∂T.jumps)
      (nhdsWithin (0 : Time) (Ioi 0)) (nhds 0) ∧
    (∀ θ : Time, IntegrableOn
      (fun z : Time => (1 - Real.exp (-((θ : ℝ)*(z : ℝ))))/(θ : ℝ))
      (Ici 1) T.jumps) := by
  have hint := (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).1
  have hnormal (θ : Time) : Integrable (fun z => Mechanism.jumpIntegrand θ z / (θ : ℝ)) T.jumps :=
    (hint θ).div_const _
  have hbig (θ : Time) (z : Time) (hz : z ∈ Ici 1) :
      Mechanism.jumpIntegrand θ z / (θ : ℝ) =
        -((1 - Real.exp (-((θ : ℝ)*(z : ℝ))))/(θ : ℝ)) := by
    rw [Mechanism.jumpIntegrand, if_neg (not_lt_of_ge hz),add_zero,neg_mul, ← neg_div]
    ring
  refine ⟨?_,?_,?_⟩
  · intro θ hθ
    have hθ' : (θ : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hθ)
    have hs := integral_add_compl (s := Iio (1 : Time)) measurableSet_Iio (hnormal θ)
    rw [compl_Iio] at hs
    have hC : (∫ z in Ici (1 : Time), Mechanism.jumpIntegrand θ z / (θ : ℝ) ∂T.jumps) =
        -(∫ z in Ici (1 : Time), (1 - Real.exp (-((θ : ℝ)*(z : ℝ))))/(θ : ℝ) ∂T.jumps) := by
      rw [← integral_neg]
      exact setIntegral_congr_fun measurableSet_Ici (hbig θ)
    rw [hC] at hs
    have hh : Mechanism.psi T 0 = -(T.killing : ℝ) := by
      simp [Mechanism.psi,Mechanism.jumpIntegrand]
    rw [hh,Mechanism.psi]
    calc
      _ = -T.drift + (T.gaussianVariance : ℝ) * (θ : ℝ) / 2 +
          (∫ z, Mechanism.jumpIntegrand θ z ∂T.jumps) / (θ : ℝ) := by
        field_simp [hθ']; ring
      _ = _ := by rw [← integral_div, ← hs]; ring
  · have hD :
      Tendsto (fun θ : Time => ∫ z in Iio (1 : Time), Mechanism.jumpIntegrand θ z / (θ : ℝ) ∂T.jumps)
        (nhdsWithin (0 : Time) (Ioi 0))
        (nhds (∫ _ : Time in Iio (1 : Time), (0 : ℝ) ∂T.jumps)) := by
      apply tendsto_integral_filter_of_dominated_convergence (fun z : Time => (z : ℝ)^2)
      · exact Eventually.of_forall fun θ => (hnormal θ).integrableOn.aestronglyMeasurable
      · have hθ : ∀ᶠ θ : Time in nhdsWithin 0 (Ioi 0), (θ : ℝ) < 1 :=
          parameter_tends_to_zero.eventually (gt_mem_nhds zero_lt_one)
        filter_upwards [eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0),hθ] with θ hp θ1
        filter_upwards [ae_restrict_mem measurableSet_Iio] with z hz
        have h := (Kyprianou.Ch10.Grey.branching_jump_secants_at_zero z).1 hz θ hp
        rw [Real.norm_eq_abs,abs_of_nonneg h.1]
        exact h.2.trans (by nlinarith [mul_le_mul_of_nonneg_right θ1.le (sq_nonneg (z : ℝ))])
      · exact small_envelope T
      · filter_upwards [ae_restrict_mem measurableSet_Iio] with z hz
        apply squeeze_zero'
        · filter_upwards [eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0)] with θ hp
          exact ((Kyprianou.Ch10.Grey.branching_jump_secants_at_zero z).1 hz θ hp).1
        · filter_upwards [eventually_mem_nhdsWithin (a := (0 : Time)) (s := Ioi 0)] with θ hp
          exact ((Kyprianou.Ch10.Grey.branching_jump_secants_at_zero z).1 hz θ hp).2
        · simpa using (parameter_tends_to_zero.mul_const ((z : ℝ)^2)).div_const 2
    simpa using hD
  · intro θ
    have hh := (hnormal θ).integrableOn.congr_fun (hbig θ) measurableSet_Ici
    simpa only [Pi.neg_def,neg_neg] using hh.neg
