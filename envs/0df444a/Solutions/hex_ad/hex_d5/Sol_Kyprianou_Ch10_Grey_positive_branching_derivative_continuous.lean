-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.positive_branching_derivative_continuous
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T12:56:23.077219+00:00
-- url     : https://prove2.me/submissions/b135a116-ef92-4d4b-99e3-14ba795e713e

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_9d.hex_84.Thm_Kyprianou_Ch10_Grey_branching_derivative_at_positive_parameter
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hM : FiniteLargeJumpFirstMoment T) :
    ContinuousOn (deriv (fun v : ℝ => Mechanism.psi T v.toNNReal)) (Ioi 0) := by
  let D := fun v : ℝ => fun z : Time => if z < 1 then (z : ℝ) * (1 - Real.exp (-v * (z : ℝ))) else
    -(z : ℝ) * Real.exp (-v * (z : ℝ))
  have hC : ContinuousOn (fun v : ℝ => ∫ z, D v z ∂T.jumps) (Ioi 0) := by
    intro r hr
    have hr : 0 < r := hr
    let B := fun z : Time => if z < 1 then (r+1) * (z : ℝ)^2 else (z : ℝ)
    let S := Ioo (r/2) (r+1)
    have hB1 : IntegrableOn (fun z : Time => (z : ℝ)^2) (Iio 1) T.jumps := by
      have hm : Measurable (fun z : Time => (z : ℝ)^2) := by fun_prop
      apply (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable
        (Eventually.of_forall (fun _ => sq_nonneg _))).mp
      have hle : (∫⁻ z in Iio (1 : Time), ENNReal.ofReal ((z : ℝ)^2) ∂T.jumps) ≤
          (∫⁻ z, min (1 : Mass) ((z : Mass)^2) ∂T.jumps) := by
        have he : (∫⁻ z in Iio (1 : Time), ENNReal.ofReal ((z : ℝ)^2) ∂T.jumps) =
          ∫⁻ z in Iio (1 : Time), min (1 : Mass) ((z : Mass)^2) ∂T.jumps := by
          apply setLIntegral_congr_fun measurableSet_Iio
          intro z hz
          have hh : (z : Mass) ≤ 1 := by exact_mod_cast (show z ≤ 1 from le_of_lt hz)
          have hs : (z : Mass)^2 ≤ 1 := by simpa using pow_le_pow_left₀ (zero_le : (0 : Mass) ≤ z) hh 2
          simp [min_eq_right hs,ENNReal.ofReal_pow]
        rw [he]
        exact lintegral_mono' Measure.restrict_le_self le_rfl
      exact ne_top_of_le_ne_top T.second_order_integrable.ne hle
    have hB2 : IntegrableOn (fun z : Time => (z : ℝ)) (Ici 1) T.jumps := by
      apply (lintegral_ofReal_ne_top_iff_integrable NNReal.continuous_coe.measurable.aestronglyMeasurable
        (Eventually.of_forall fun z : Time => z.coe_nonneg)).mp
      simpa using hM.ne
    have hB : Integrable B T.jumps := by
      change Integrable ((Iio (1 : Time)).piecewise (fun z => (r+1) * (z : ℝ)^2) (fun z => (z : ℝ))) T.jumps
      exact Integrable.piecewise measurableSet_Iio (hB1.const_mul _) (by simpa only [compl_Iio] using hB2)
    have hD (v : ℝ) : Measurable (D v) := by
      unfold D
      exact Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)
    have hBound (z : Time) (v : ℝ) (hv : v ∈ S) : ‖D v z‖ ≤ B z := by
      have hv0 : 0 ≤ v := (half_pos hr).le.trans hv.1.le
      have hvP : 0 ≤ v * (z : ℝ) := mul_nonneg hv0 z.coe_nonneg
      have hExp0 : 0 ≤ Real.exp (-v * (z : ℝ)) := (Real.exp_pos _).le
      have hExp1 : Real.exp (-v * (z : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by rw [neg_mul]; exact neg_nonpos.mpr hvP)
      rw [Real.norm_eq_abs]
      by_cases hz : z < 1
      · rw [show D v z = (z : ℝ) * (1 - Real.exp (-v * (z : ℝ))) from if_pos hz, abs_of_nonneg
          (mul_nonneg z.coe_nonneg (sub_nonneg.mpr hExp1)),show B z = (r+1) * (z : ℝ)^2 from if_pos hz]
        have hsec : 1 - Real.exp (-v * (z : ℝ)) ≤ v * (z : ℝ) := by
          linarith [Real.add_one_le_exp (-v * (z : ℝ)), neg_mul v (z : ℝ)]
        calc
          _ ≤ (z : ℝ) * (v * (z : ℝ)) := mul_le_mul_of_nonneg_left hsec z.coe_nonneg
          _ = v * (z : ℝ)^2 := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right hv.2.le (sq_nonneg _)
      · rw [show D v z = -(z : ℝ) * Real.exp (-v * (z : ℝ)) from if_neg hz, neg_mul,
          abs_neg,abs_of_nonneg (mul_nonneg z.coe_nonneg hExp0),show B z = (z : ℝ) from if_neg hz]
        exact mul_le_of_le_one_right z.coe_nonneg hExp1
    have hh : Tendsto (fun v : ℝ => ∫ z, D v z ∂T.jumps) (nhds r)
        (nhds (∫ z, D r z ∂T.jumps)) := by
      apply tendsto_integral_filter_of_dominated_convergence B
      · exact Eventually.of_forall fun v => (hD v).aestronglyMeasurable
      · have hNear : ∀ᶠ v : ℝ in nhds r, v ∈ S :=
          Ioo_mem_nhds (by linarith) (by linarith)
        exact hNear.mono fun v hv => Eventually.of_forall fun z => hBound z v hv
      · exact hB
      · apply Eventually.of_forall
        intro z
        have H : Continuous (fun v : ℝ => D v z) := by
          by_cases hz : z < 1 <;> simp only [D,hz,if_true,if_false] <;> fun_prop
        exact H.continuousAt
    exact hh.mono_left nhdsWithin_le_nhds
  have hEq (r : ℝ) (hr : r ∈ Ioi (0 : ℝ)) :
      deriv (fun v : ℝ => Mechanism.psi T v.toNNReal) r =
        -T.drift + (T.gaussianVariance : ℝ)*r + ∫ z, D r z ∂T.jumps := by
    have hp : 0 < r.toNNReal := Real.toNNReal_pos.mpr hr
    have h := (Kyprianou.Ch10.Grey.branching_derivative_at_positive_parameter T hM r.toNNReal hp).2.deriv
    simpa only [D,Real.coe_toNNReal _ (le_of_lt hr)] using h
  have hAux : Continuous (fun r : ℝ => -T.drift + (T.gaussianVariance : ℝ)*r) := by fun_prop
  exact (hAux.continuousOn.add hC).congr (fun r hr => hEq r hr)
