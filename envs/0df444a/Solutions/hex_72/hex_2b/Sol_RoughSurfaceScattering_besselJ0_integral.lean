-- Prove2me | solution 1 for RoughSurfaceScattering.besselJ0_integral
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-27T07:22:29.955807+00:00
-- url     : https://prove2.me/submissions/817b5814-7c17-4dba-a3f1-5133170b6309

import Mathlib
import Definitions.hex_93.hex_e2.Def_RoughSurfaceScattering_Basic

open MeasureTheory Metric Filter Topology Real Finset
open RoughSurfaceScattering



lemma wallis_prod (m : ℕ) :
    ∏ i ∈ range m, (2 * (i : ℝ) + 1) / (2 * i + 2) =
      ((2 * m).factorial : ℝ) / (4 ^ m * (m.factorial : ℝ) ^ 2) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [prod_range_succ, ih, show 2 * (m + 1) = 2 * m + 1 + 1 by ring, Nat.factorial_succ,
      Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    field_simp
    ring

lemma integral_term (x : ℝ) (m : ℕ) :
    ∫ θ in (0 : ℝ)..π, (-1 : ℝ) ^ m * (x * sin θ) ^ (2 * m) / ((2 * m).factorial : ℝ) =
      π * ((-1 : ℝ) ^ m * (x / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2)) := by
  have e : (fun θ => (-1 : ℝ) ^ m * (x * sin θ) ^ (2 * m) / ((2 * m).factorial : ℝ)) =
      fun θ => ((-1 : ℝ) ^ m * x ^ (2 * m) / ((2 * m).factorial : ℝ)) * sin θ ^ (2 * m) := by
    funext θ; rw [mul_pow]; ring
  rw [e, intervalIntegral.integral_const_mul, integral_sin_pow_even, wallis_prod]
  have hf : ((2 * m).factorial : ℝ) ≠ 0 := by positivity
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  rw [div_pow, show (2 : ℝ) ^ (2 * m) = 4 ^ m by rw [pow_mul]; norm_num]
  field_simp

theorem solution (x : ℝ) :
    besselJ0 x = 1 / Real.pi * ∫ θ in (0 : ℝ)..Real.pi, Real.cos (x * Real.sin θ) := by
  have hs : Summable fun m : ℕ => |x| ^ (2 * m) / ((2 * m).factorial : ℝ) :=
    (Real.summable_pow_div_factorial |x|).comp_injective
      (fun a b h => by simpa using h)
  have hsum : HasSum (fun m : ℕ => ∫ θ in (0 : ℝ)..π,
      (-1 : ℝ) ^ m * (x * sin θ) ^ (2 * m) / ((2 * m).factorial : ℝ))
      (∫ θ in (0 : ℝ)..π, cos (x * sin θ)) := by
    refine intervalIntegral.hasSum_integral_of_dominated_convergence
      (fun m _ => |x| ^ (2 * m) / ((2 * m).factorial : ℝ)) (fun m => ?_) (fun m => ?_) ?_ ?_ ?_
    · exact (Continuous.aestronglyMeasurable (by fun_prop))
    · refine ae_of_all _ fun θ _ => ?_
      rw [Real.norm_eq_abs, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by positivity : (0 : ℝ) < ((2 * m).factorial : ℝ)), abs_pow]
      refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) ?_ _) (by positivity)
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg _) (abs_sin_le_one θ)
    · exact ae_of_all _ fun θ _ => hs
    · exact intervalIntegrable_const
    · exact ae_of_all _ fun θ _ => by
        have := Real.hasSum_cos (x * sin θ)
        simpa [mul_comm] using this
  have h2 := hsum.div_const π
  simp only [integral_term] at h2
  have hpi : π ≠ 0 := Real.pi_ne_zero
  have e : (fun m : ℕ => π * ((-1 : ℝ) ^ m * (x / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2)) / π) =
      fun m => (-1 : ℝ) ^ m * (x / 2) ^ (2 * m) / ((m.factorial : ℝ) ^ 2) := by
    funext m; field_simp
  rw [e] at h2
  unfold besselJ0
  rw [h2.tsum_eq]
  ring
