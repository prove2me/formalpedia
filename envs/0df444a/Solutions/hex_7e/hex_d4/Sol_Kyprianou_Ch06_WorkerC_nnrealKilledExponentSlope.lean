-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.nnrealKilledExponentSlope
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T22:40:08.589702+00:00
-- url     : https://prove2.me/submissions/3e1dbdc5-ebb4-4e52-b660-02d8263ccf11

import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
set_option autoImplicit false
open Kyprianou.Ch06

theorem solution
    (kill d : NNReal) (nu : Measure NNReal)
    (hInt : (∫⁻ y : NNReal, ENNReal.ofReal (min 1 (y : Real)) ∂nu) < ⊤) :
    Tendsto (fun q : Real => ((kill : Real) + (d : Real) * q +
      (∫⁻ y : NNReal, ENNReal.ofReal
        (1 - Real.exp (-q * (y : Real))) ∂nu).toReal) / q)
      atTop (nhds (d : Real)) := by
  have hnonneg : 0 ≤ᵐ[nu] fun x : NNReal => min 1 (x : ℝ) :=
    Eventually.of_forall fun x => le_min zero_le_one x.coe_nonneg
  have hbound : Integrable (fun x : NNReal => min 1 (x : ℝ)) nu :=
    ⟨(by fun_prop : Continuous (fun x : NNReal => min 1 (x : ℝ))).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnonneg).mpr hInt⟩
  have hjump : Tendsto (fun q : ℝ =>
      ∫ x : NNReal, (1 - Real.exp (-q * (x : ℝ))) / q ∂nu) atTop (nhds 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (l := (atTop : Filter ℝ)) (μ := nu)
      (F := fun q (x : NNReal) => (1 - Real.exp (-q * (x : ℝ))) / q)
      (f := fun _ => (0 : ℝ)) (fun x : NNReal => min 1 (x : ℝ)) ?_ ?_ hbound ?_
    · simpa using h
    · exact Eventually.of_forall fun q =>
        (by fun_prop : Continuous (fun x : NNReal =>
          (1 - Real.exp (-q * (x : ℝ))) / q)).aestronglyMeasurable
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with q hq
      filter_upwards [] with x
      have ht : 0 < q := zero_lt_one.trans_le hq
      have hx : 0 ≤ (x : ℝ) := x.coe_nonneg
      have he : Real.exp (-q * (x : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ht.le hx])
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr he) ht.le)]
      apply le_min
      · apply (div_le_iff₀ ht).mpr
        nlinarith [Real.exp_pos (-q * (x : ℝ))]
      · apply (div_le_iff₀ ht).mpr
        linarith [Real.add_one_le_exp (-q * (x : ℝ))]
    · filter_upwards [] with x
      have hx : 0 ≤ (x : ℝ) := x.coe_nonneg
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_inv_atTop_zero : Tendsto (fun q : ℝ => q⁻¹) atTop (nhds 0))
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
        exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [mul_nonneg hq.le hx]))) hq.le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
        rw [← one_div]
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-q * (x : ℝ))]) hq.le
  have hk : Tendsto (fun q : ℝ => (kill : ℝ) / q) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero : Tendsto (fun q : ℝ => q⁻¹) atTop (nhds 0)).const_mul
        (kill : ℝ)
  have hsum := (hk.add (tendsto_const_nhds : Tendsto
    (fun _ : ℝ => (d : ℝ)) atTop (nhds (d : ℝ)))).add hjump
  apply (show Tendsto (fun q : ℝ => (kill : ℝ) / q + (d : ℝ) +
    ∫ x : NNReal, (1 - Real.exp (-q * (x : ℝ))) / q ∂nu) atTop
    (nhds (d : ℝ)) by simpa using hsum).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
  have hp : 0 ≤ᵐ[nu] fun x : NNReal => 1 - Real.exp (-q * (x : ℝ)) :=
    Eventually.of_forall fun x => sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (by nlinarith [mul_nonneg hq.le x.coe_nonneg]))
  have hm : AEStronglyMeasurable
      (fun x : NNReal => 1 - Real.exp (-q * (x : ℝ))) nu :=
    (by fun_prop : Continuous (fun x : NNReal =>
      1 - Real.exp (-q * (x : ℝ)))).aestronglyMeasurable
  rw [← integral_eq_lintegral_of_nonneg_ae hp hm, integral_div]
  field_simp [hq.ne'] <;> ring
