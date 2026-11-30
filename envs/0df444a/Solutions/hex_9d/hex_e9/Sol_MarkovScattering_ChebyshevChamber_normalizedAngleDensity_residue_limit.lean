-- Prove2me | solution 1 for MarkovScattering.ChebyshevChamber.normalizedAngleDensity_residue_limit
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T04:37:36.321136+00:00
-- url     : https://prove2.me/submissions/1d162d7e-5207-474c-a530-6372bfe0475f

import Theorems.hex_14.hex_63.Thm_MarkovScattering_ChebyshevChamber_normalizedAngleDensity_eq_sine_quotient
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial
import Definitions.hex_cb.hex_c5.Def_MarkovScattering_ChebyshevChamberResidue

open Filter Topology Polynomial Polynomial.Chebyshev Real MarkovScattering.ChebyshevChamber

private theorem cos_ne_zero_of_sin_eq_zero {x : ℝ} (h : sin x = 0) : cos x ≠ 0 := by
  intro hz
  have hunit := sin_sq_add_cos_sq x
  rw [h, hz] at hunit
  norm_num at hunit

private theorem tendsto_sine_slope (M θ₀ : ℝ) (hcut : sin (M * θ₀) = 0) :
    Tendsto (fun θ : ℝ => sin (M * θ) / (θ - θ₀)) (𝓝[≠] θ₀) (𝓝 (M * cos (M * θ₀))) := by
  have h : HasDerivAt (fun θ : ℝ => sin (M * θ)) (M * cos (M * θ₀)) θ₀ := by
    simpa [mul_comm] using ((hasDerivAt_id θ₀).const_mul M).sin
  have h' := hasDerivAt_iff_tendsto_slope.mp h
  rw [slope_fun_def_field] at h'
  simpa only [hcut, sub_zero] using h'

theorem solution (d : ℤ) (hd : d ≠ 1) (P : ℝ → ℝ → ℝ)
    (θ₀ : ℝ) (hP : ContinuousAt (fun θ => P (cos (((d - 1 : ℤ) : ℝ) * θ))
      (cos ((d : ℝ) * θ))) θ₀)
    (hcut : sin ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀) = 0)
    (hder : (((d - 1 : ℤ) : ℝ) * (d : ℝ)) *
      cos ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀) ≠ 0) :
    Tendsto (fun θ => (θ - θ₀) * normalizedAngleDensity d P θ) (𝓝[≠] θ₀)
      (𝓝 ((P (cos (((d - 1 : ℤ) : ℝ) * θ₀)) (cos ((d : ℝ) * θ₀)) *
          sin (((d - 1 : ℤ) : ℝ) * θ₀) * sin ((d : ℝ) * θ₀)) /
        ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * cos ((((d - 1 : ℤ) : ℝ) * (d : ℝ)) * θ₀)))) := by
  let m : ℝ := ((d - 1 : ℤ) : ℝ)
  let M : ℝ := m * (d : ℝ)
  have hslope := tendsto_sine_slope M θ₀ hcut
  have hleft : ContinuousAt (fun θ : ℝ => sin (m * θ)) θ₀ :=
    (continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
  have hright : ContinuousAt (fun θ : ℝ => sin ((d : ℝ) * θ)) θ₀ :=
    (continuous_sin.comp (continuous_const.mul continuous_id)).continuousAt
  have numerator := (hP.mul hleft).mul hright
  have hlimit := (numerator.tendsto.mono_left nhdsWithin_le_nhds).div hslope hder
  apply hlimit.congr'
  have side : ∀ᶠ θ in 𝓝[≠] θ₀, sin ((d : ℝ) * θ) ≠ 0 := by
    by_cases hside : sin ((d : ℝ) * θ₀) = 0
    · have hd₀ : (d : ℝ) ≠ 0 := by
        intro hd₀
        exact hder (by rw [hd₀, mul_zero, zero_mul])
      have hnz := mul_ne_zero hd₀ (cos_ne_zero_of_sin_eq_zero hside)
      filter_upwards [(tendsto_sine_slope d θ₀ hside).eventually (eventually_ne_nhds hnz)] with θ hθ
      intro hz
      exact hθ (by rw [hz, zero_div])
    · have sideT : Tendsto (fun θ : ℝ => sin ((d : ℝ) * θ)) (𝓝[≠] θ₀)
          (𝓝 (sin ((d : ℝ) * θ₀))) := hright.tendsto.mono_left nhdsWithin_le_nhds
      exact sideT.eventually (eventually_ne_nhds hside)
  filter_upwards [side] with θ hθ
  change (P (cos (m * θ)) (cos ((d : ℝ) * θ)) * sin (m * θ) * sin ((d : ℝ) * θ)) /
    (sin (M * θ) / (θ - θ₀)) = (θ - θ₀) * normalizedAngleDensity d P θ
  rw [normalizedAngleDensity_eq_sine_quotient d hd P θ hθ, div_div_eq_mul_div]
  dsimp [m, M]
  ring
