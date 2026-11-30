-- Prove2me | solution 1 for MarkovScattering.BeamNormalAsymmetry.G_pi_sub
-- status  : ACCEPTED   (prove)
-- author  : @jleeg
-- created : 2026-11-30T06:28:19.309388+00:00
-- url     : https://prove2.me/submissions/f635a992-957a-42c3-8ce6-399b01ae1180

import Definitions.hex_b1.hex_1d.Def_MarkovScattering_BeamNormal
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

namespace MarkovScattering.BeamNormalAsymmetry
open Real Filter Topology
/-- Reflection `θ ↦ π - θ` exchanges `a` and `d`. -/
lemma aa_pi_sub (θ : ℝ) : aa (π - θ) = dd θ := by
  unfold aa dd; rw [Real.cos_pi_sub]; ring
lemma dd_pi_sub (θ : ℝ) : dd (π - θ) = aa θ := by
  unfold aa dd; rw [Real.cos_pi_sub]; ring
/-- Statement 2 (any mass): the numerator is odd under `θ ↦ π - θ`. -/
theorem numer_pi_sub (κ θ : ℝ) : numer κ (π - θ) = - numer κ θ := by
  unfold numer
  rw [aa_pi_sub, dd_pi_sub, Real.cos_pi_sub, Real.sin_pi_sub]; ring
lemma W_pi_sub (κ θ : ℝ) : W κ (π - θ) = W κ θ := by
  unfold W retOdds; rw [Real.sin_pi_sub]
/-- Statement 2 (any mass): `G(κ, π - θ) = -G(κ, θ)`. -/
theorem _root_.solution (κ θ : ℝ) : G κ (π - θ) = - G κ θ := by
  unfold G
  rw [numer_pi_sub, W_pi_sub, Real.sin_pi_sub]; ring
