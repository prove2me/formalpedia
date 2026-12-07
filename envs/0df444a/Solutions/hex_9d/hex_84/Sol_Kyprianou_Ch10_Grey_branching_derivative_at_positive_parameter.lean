-- Prove2me | solution 1 for Kyprianou.Ch10.Grey.branching_derivative_at_positive_parameter
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T11:46:48.179056+00:00
-- url     : https://prove2.me/submissions/1dae877a-5033-45f2-a00a-d5bbb11adbc7

import Definitions.hex_40.hex_b4.Def_Kyprianou_Ch10_Core01
import Theorems.hex_26.hex_18.Thm_Kyprianou_Ch10_Grey_branching_psi_continuous_convex
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Exp

set_option autoImplicit false
open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology
open Kyprianou.Ch10

theorem solution (T : Mechanism.Parameters) (hM : FiniteLargeJumpFirstMoment T)
    (θ : Time) (hθ : 0 < θ) :
    let F := fun z : Time => if z < 1 then (z : ℝ) * (1 - Real.exp (-(θ : ℝ) * (z : ℝ))) else
      -(z : ℝ) * Real.exp (-(θ : ℝ) * (z : ℝ))
    Integrable F T.jumps ∧
      HasDerivAt (fun v : ℝ => Mechanism.psi T (Real.toNNReal v))
      (-T.drift + (T.gaussianVariance : ℝ) * (θ : ℝ) + ∫ z, F z ∂T.jumps) (θ : ℝ) := by
  let r := (θ : ℝ)
  let D := fun v : ℝ => fun z : Time => if z < 1 then (z : ℝ) * (1 - Real.exp (-v * (z : ℝ))) else
      -(z : ℝ) * Real.exp (-v * (z : ℝ))
  let J := fun v : ℝ => fun z : Time => Real.exp (-v * (z : ℝ)) - 1 +
    (if z < 1 then v * (z : ℝ) else 0)
  let B := fun z : Time => if z < 1 then (r+1) * (z : ℝ)^2 else (z : ℝ)
  let S := Ioo (r/2) (r+1)
  have hr : 0 < r := by exact_mod_cast hθ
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
  have hJ (v : ℝ) : Measurable (J v) := by
    unfold J
    exact (by fun_prop : Measurable (fun z : Time => Real.exp (-v * (z : ℝ)) - 1)).add
      (Measurable.ite measurableSet_Iio (by fun_prop) measurable_const)
  have hD (v : ℝ) : Measurable (D v) := by
    unfold D
    exact Measurable.ite measurableSet_Iio (by fun_prop) (by fun_prop)
  have hJr : Integrable (J r) T.jumps := by
    have he : J r = Mechanism.jumpIntegrand θ := by
      funext z
      simp only [J,r,Mechanism.jumpIntegrand,neg_mul]
    rw [he]
    exact (Kyprianou.Ch10.Grey.branching_psi_continuous_convex T).1 θ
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
  have hder (z : Time) (v : ℝ) (_ : v ∈ S) : HasDerivAt (fun a => J a z) (D v z) v := by
    have he (a : ℝ) : -a * (z : ℝ) = -(z : ℝ) * a := by ring
    have hE : HasDerivAt (fun a : ℝ => Real.exp (-(z : ℝ) * a) - 1)
        (Real.exp (-(z : ℝ) * v) * -(z : ℝ)) v := by
      simpa only [id_eq,mul_one] using (((hasDerivAt_id v).const_mul (-(z : ℝ))).exp).sub_const 1
    by_cases hz : z < 1
    · have hh := hE.add ((hasDerivAt_id v).mul_const (z : ℝ))
      have h' : Real.exp (-(z : ℝ) * v) * -(z : ℝ) + 1 * (z : ℝ) = D v z := by
        simp only [D,he,hz,if_true]
        ring
      rw [← h']
      refine hh.congr_of_eventuallyEq (Eventually.of_forall fun a => ?_)
      simp only [J,he,hz,if_true,id_eq,Pi.add_apply]
    · have h' : Real.exp (-(z : ℝ) * v) * -(z : ℝ) = D v z := by
        simp only [D,he,hz,if_false]
        ring
      rw [← h']
      simpa only [J,he,hz,if_false,add_zero] using hE
  have hI := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := J) (F' := D) (bound := B) (Ioo_mem_nhds (by linarith : r/2 < r) (by linarith : r < r+1))
    (Eventually.of_forall (fun v => (hJ v).aestronglyMeasurable)) hJr (hD r).aestronglyMeasurable
    (Eventually.of_forall hBound) hB (Eventually.of_forall hder)
  refine ⟨hI.1,?_⟩
  have hP := (((hasDerivAt_id r).const_mul (-T.drift)).add
    (((hasDerivAt_id r).pow 2).const_mul (T.gaussianVariance : ℝ) |>.div_const 2)).add hI.2
  have hP' := hP.const_add (-(T.killing : ℝ))
  have hD' := hP'.congr_deriv (show _ = -T.drift + (T.gaussianVariance : ℝ) * r +
      ∫ z, D r z ∂T.jumps by simp; ring)
  apply hD'.congr_of_eventuallyEq
  filter_upwards [lt_mem_nhds hr] with v hv
  simp only [Mechanism.psi,Real.coe_toNNReal _ hv.le,J,Mechanism.jumpIntegrand,Pi.add_apply,Pi.pow_apply,id_eq]
  ring
