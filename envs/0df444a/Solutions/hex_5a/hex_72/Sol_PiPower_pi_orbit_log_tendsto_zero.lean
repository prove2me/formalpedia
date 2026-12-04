-- Prove2me | solution 1 for PiPower.pi_orbit_log_tendsto_zero
-- status  : ACCEPTED   (prove)
-- author  : @Yin-Kai Yu (余荫铠)
-- created : 2026-12-04T12:04:01.758132+00:00
-- url     : https://prove2.me/submissions/e9c99083-8c47-4b1d-ab7f-ad890baabb67

import Mathlib
import Definitions.hex_aa.hex_7e.Def_PiPower_DigitChanges
import Definitions.hex_2e.hex_c0.Def_PiBaseB_Approximation
import Theorems.hex_62.hex_16.Thm_PiNormality_RestrictedComparison_pi_power_denominator_lower_bound
import Theorems.hex_4e.hex_01.Thm_PiNormality_SmoothDenominators_scaled_orbit_distance
import Theorems.hex_8d.hex_5e.Thm_PiPower_orbit_log_tendsto_zero
open Filter

namespace PiNormality.RestrictedComparison





theorem pi_scaled_orbit_distance {b H : ℕ} (hb : 2 ≤ b) (hH : 0 < H) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ p : ℤ,
      (b : ℝ) ^ (-(ε * n)) < |(b : ℝ) ^ n * ((H : ℝ) * Real.pi) - (p : ℝ)| :=
  PiNormality.SmoothDenominators.scaled_orbit_distance pi_power_denominator_lower_bound hb hH hε

end PiNormality.RestrictedComparison
open Filter
open scoped Topology BigOperators
open PiNormality PiPower
theorem solution (b : ℕ) (hb : 2 ≤ b) :
    Tendsto (fun n : ℕ => -Real.log (nearestIntegerDistance ((b : ℝ) ^ n * Real.pi)) /
      ((n : ℝ) * Real.log b)) atTop (𝓝 0) := by
  apply orbit_log_tendsto_zero hb
  intro ε hε
  filter_upwards [PiNormality.RestrictedComparison.pi_scaled_orbit_distance (H := 1) hb
    (by decide) hε] with n hn
  simpa only [Nat.cast_one, one_mul, nearestIntegerDistance] using
    hn (round ((b : ℝ) ^ n * Real.pi))
