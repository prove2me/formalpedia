-- Prove2me | solution 1 for Kyprianou.Ch05.killedLaplaceExponentSlopeLimitV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T22:21:42.612946+00:00
-- url     : https://prove2.me/submissions/faf011f6-892d-40e9-a540-b1b57787c89a

import Mathlib
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
open MeasureTheory Filter Set Kyprianou.Ch05
open scoped NNReal ENNReal Topology
set_option autoImplicit false
/-- The normalised killed Laplace exponent converges to the drift. -/
theorem solution
    (eta d : ℝ) (Pi : Measure ℝ) (Phi : ℝ → ℝ)
    (hTriplet : IsKilledLaplaceTriplet eta d Pi Phi) :
    Tendsto (fun θ : ℝ => Phi θ / θ) atTop (nhds d) := by
  obtain ⟨heta, hd, hPi, hInt, hPhi⟩ := hTriplet
  let μ := Pi.restrict (Ioi (0 : ℝ))
  have hmem : ∀ᵐ x ∂μ, 0 < x := ae_restrict_mem measurableSet_Ioi
  have hnonneg : 0 ≤ᵐ[μ] fun x : ℝ => min 1 x := by
    filter_upwards [hmem] with x hx
    exact le_min zero_le_one hx.le
  have hbound : Integrable (fun x : ℝ => min 1 x) μ :=
    ⟨(by fun_prop : Continuous (fun x : ℝ => min 1 x)).aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal hnonneg).mpr hInt⟩
  have hjump : Tendsto (fun θ : ℝ =>
      ∫ x, (1 - Real.exp (-θ * x)) / θ ∂μ) atTop (nhds 0) := by
    have h := tendsto_integral_filter_of_dominated_convergence
      (l := (atTop : Filter ℝ)) (μ := μ)
      (F := fun θ x : ℝ => (1 - Real.exp (-θ * x)) / θ)
      (f := fun _ => (0 : ℝ)) (fun x : ℝ => min 1 x) ?_ ?_ hbound ?_
    · simpa using h
    · exact Eventually.of_forall (fun θ =>
        (by fun_prop : Continuous (fun x : ℝ =>
          (1 - Real.exp (-θ * x)) / θ)).aestronglyMeasurable)
    · filter_upwards [eventually_ge_atTop (1 : ℝ)] with θ hθ
      filter_upwards [hmem] with x hx
      have ht : 0 < θ := zero_lt_one.trans_le hθ
      have he : Real.exp (-θ * x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [mul_nonneg ht.le hx.le])
      rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sub_nonneg.mpr he) ht.le)]
      apply le_min
      · apply (div_le_iff₀ ht).mpr
        nlinarith [Real.exp_pos (-θ * x)]
      · apply (div_le_iff₀ ht).mpr
        linarith [Real.add_one_le_exp (-θ * x)]
    · filter_upwards [hmem] with x hx
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
        (tendsto_inv_atTop_zero : Tendsto (fun θ : ℝ => θ⁻¹) atTop (nhds 0))
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
        exact div_nonneg (sub_nonneg.mpr (Real.exp_le_one_iff.mpr
          (by nlinarith [mul_nonneg hθ.le hx.le]))) hθ.le
      · filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
        rw [← one_div]
        exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-θ * x)]) hθ.le
  have hk : Tendsto (fun θ : ℝ => eta / θ) atTop (nhds 0) := by
    simpa [div_eq_mul_inv] using
      (tendsto_inv_atTop_zero :
        Tendsto (fun θ : ℝ => θ⁻¹) atTop (nhds 0)).const_mul eta
  have hsum := (hk.add (tendsto_const_nhds :
    Tendsto (fun _ : ℝ => d) atTop (nhds d))).add hjump
  apply (show Tendsto (fun θ : ℝ => eta / θ + d +
    ∫ x, (1 - Real.exp (-θ * x)) / θ ∂μ) atTop (nhds d) by
      simpa using hsum).congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with θ hθ
  rw [hPhi θ hθ.le, integral_div]
  field_simp [hθ.ne'] <;> ring
