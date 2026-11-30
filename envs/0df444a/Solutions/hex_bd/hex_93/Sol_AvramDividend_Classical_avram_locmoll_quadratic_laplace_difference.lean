-- Prove2me | solution 1 for AvramDividend.Classical.avram_locmoll_quadratic_laplace_difference
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-27T10:04:15.132797+00:00
-- url     : https://prove2.me/submissions/bd802273-0df7-4404-a697-f1c24f5e0fba

import Mathlib
import Theorems.hex_10.hex_f6.Thm_AvramDividend_Classical_levyWeight_integrable
import Theorems.hex_4f.hex_44.Thm_AvramDividend_Classical_levy_exponential_generatorIntegrable_of_moment
import Theorems.hex_ce.hex_ee.Thm_AvramDividend_Classical_generatorIntegrand_exp_mul
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
open MeasureTheory Set Filter AvramDividend.Classical
open scoped NNReal ENNReal Topology
noncomputable section
set_option autoImplicit false

theorem solution
    {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (X : SpectrallyNegativeLevy P 𝓕)
    (ρ θ : ℝ) (hρ : 0 ≤ ρ) (hθ : 0 ≤ θ) :
    X.ψ (ρ + 2*θ) - 2 * X.ψ (ρ+θ) + X.ψ ρ =
      X.σ^2 * θ^2 + ∫ y in Iio (0 : ℝ), Real.exp (ρ*y) * (Real.exp (θ*y)-1)^2 ∂X.ν := by 
  let g : ℝ → ℝ → ℝ := fun r y => Real.exp (r*y) - 1 -
    r*y*(Ioo (-1 : ℝ) 1).indicator 1 y
  have hw : IntegrableOn (fun y : ℝ => min 1 (y^2)) (Iio (0 : ℝ)) X.ν :=
    (levyWeight_integrable X).integrableOn
  have hint (r : ℝ) (hr : 0 ≤ r) : IntegrableOn (g r) (Iio (0 : ℝ)) X.ν := by
    have h := levy_exponential_generatorIntegrable_of_moment X r 0 hr hw
    change IntegrableOn (fun y : ℝ => SpectrallyNegativeLevy.generatorIntegrand
      (fun z : ℝ => Real.exp (r*z)) 0 y) (Iio (0 : ℝ)) X.ν at h
    simpa only [g,generatorIntegrand_exp_mul,mul_zero,Real.exp_zero,one_mul] using h
  have h0 := hint ρ hρ
  have h1 := hint (ρ+θ) (add_nonneg hρ hθ)
  have h2 := hint (ρ+2*θ) (add_nonneg hρ (mul_nonneg (by norm_num) hθ))
  have hp (y : ℝ) : g (ρ+2*θ) y - 2*g (ρ+θ) y + g ρ y =
      Real.exp (ρ*y) * (Real.exp (θ*y)-1)^2 := by
    dsimp [g]
    rw [show (ρ+2*θ)*y = ρ*y + (θ*y+θ*y) by ring,Real.exp_add,Real.exp_add,
      show (ρ+θ)*y = ρ*y+θ*y by ring,Real.exp_add]
    ring
  have hj := integral_add (h2.sub (h1.const_mul 2)) h0
  change (∫ y in Iio (0 : ℝ), g (ρ+2*θ) y - 2*g (ρ+θ) y + g ρ y ∂X.ν) =
    (∫ y in Iio (0 : ℝ), g (ρ+2*θ) y - 2*g (ρ+θ) y ∂X.ν) +
      (∫ y in Iio (0 : ℝ), g ρ y ∂X.ν) at hj
  rw [integral_sub h2 (h1.const_mul 2),integral_const_mul] at hj
  have hEq : (fun y : ℝ => (g (ρ+2*θ) y - 2*g (ρ+θ) y) + g ρ y) =
      (fun y : ℝ => Real.exp (ρ*y)*(Real.exp (θ*y)-1)^2) := funext hp
  change (∫ y in Iio (0 : ℝ), g (ρ+2*θ) y - 2*g (ρ+θ) y + g ρ y ∂X.ν) =
      _ at hj
  rw [hEq] at hj
  change (X.c*(ρ+2*θ) + X.σ^2*(ρ+2*θ)^2/2 + (∫ y in Iio (0 : ℝ),g (ρ+2*θ) y ∂X.ν)) -
    2*(X.c*(ρ+θ)+X.σ^2*(ρ+θ)^2/2+(∫ y in Iio (0 : ℝ),g (ρ+θ) y ∂X.ν)) +
    (X.c*ρ+X.σ^2*ρ^2/2+(∫ y in Iio (0 : ℝ),g ρ y ∂X.ν)) = _
  linear_combination -hj
