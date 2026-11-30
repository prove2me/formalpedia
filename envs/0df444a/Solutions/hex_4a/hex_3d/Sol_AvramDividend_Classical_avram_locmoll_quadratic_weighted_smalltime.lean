-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_quadratic_weighted_smalltime
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T09:33:48.494295+00:00
-- url     : https://prove2.me/submissions/ad804e8d-5dad-4a2c-a097-b1adad489362

import Mathlib
import Theorems.hex_aa.hex_02.Thm_AvramDividend_Classical_avram_wave6_01_original_finite_exponential_test_small_time_source_derivative
import Theorems.hex_bd.hex_93.Thm_AvramDividend_Classical_avram_locmoll_quadratic_laplace_difference
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (ρ θ : ℝ) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) :
    Tendsto (fun h : ℝ => (∫ ω, Real.exp (ρ * X.X h.toNNReal ω) *
      (Real.exp (θ * X.X h.toNNReal ω) - 1)^2 ∂P) / h)
      (𝓝[>] (0 : ℝ)) (𝓝 (X.σ^2 * θ^2 +
        ∫ y in Iio (0 : ℝ), Real.exp (ρ*y)*(Real.exp (θ*y)-1)^2 ∂X.ν)) := by 
  classical
  let I := Finset.range 3
  let c : ℕ → ℝ := fun i => if i = 1 then -2 else 1
  let rate : ℕ → ℝ := fun i => ρ + (i : ℝ)*θ
  have hrates : ∀ i ∈ I, 0 ≤ rate i := fun i hi => add_nonneg hρ (mul_nonneg (Nat.cast_nonneg i) hθ)
  have hp (z : ℝ) : (∑ i ∈ I,c i*Real.exp (rate i*z)) =
      Real.exp (ρ*z)*(Real.exp (θ*z)-1)^2 := by
    simp [I,c,rate,Finset.sum_range_succ]
    rw [show (ρ+2*θ)*z = ρ*z+(θ*z+θ*z) by ring,Real.exp_add,Real.exp_add,
      show (ρ+θ)*z = ρ*z+θ*z by ring,Real.exp_add]
    ring
  have hc : (∑ i ∈ I,c i) = 0 := by norm_num [I,c,Finset.sum_range_succ]
  have hlim : (∑ i ∈ I,c i*laplaceExponent X.c X.σ X.ν (rate i)) =
      X.σ^2 * θ^2 + ∫ y in Iio (0 : ℝ), Real.exp (ρ*y)*(Real.exp (θ*y)-1)^2 ∂X.ν := by
    change (∑ i ∈ I,c i*X.ψ (rate i)) = _
    simp [I,c,rate,Finset.sum_range_succ]
    have he := avram_locmoll_quadratic_laplace_difference X ρ θ hρ hθ
    convert he using 1 <;> ring
  have h := avram_wave6_01_original_finite_exponential_test_small_time_source_derivative X I c rate hrates
  simp only [hc,sub_zero,hp,hlim] at h
  exact h
