-- Prove2me | solution 1 for RamanujanLostNotebook.PartI.theorem_13_9_3_entire
-- status  : ACCEPTED   (prove)
-- author  : @FormallyCorrect
-- created : 2026-12-10T17:34:58.685726+00:00
-- url     : https://prove2.me/submissions/07390036-112b-47de-8d0b-f583a1549291

import Definitions.hex_65.hex_dc.Def_RamanujanLostNotebook_PartI_ch13_ch13Partial
import Mathlib

set_option linter.all false
set_option linter.deprecated false

/-!
# Prove2Me node `RamanujanLostNotebook.PartI.theorem_13_9_3_entire`

Title: Partial theta is entire.
Source: G. E. Andrews and B. C. Berndt, Ramanujan's Lost Notebook, Part I, Springer 2005, Chapter 13, Theorem 13.9.3, p. 304.
Follows from: no rnote counterpart found; prove from the platform definitions.
-/
open Filter Set
open scoped Topology
namespace RamanujanLostNotebook.PartI
end RamanujanLostNotebook.PartI

open RamanujanLostNotebook.PartI
theorem solution (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1 / 4) :
    Differentiable ℂ (ch13Partial (q : ℂ)) ∧
    (∀ a : ℂ, Summable (fun n : ℕ => a ^ n * (q : ℂ) ^ (n * n))) := by
  have hq : q < 1 := by linarith
  have hnorm (R : ℝ) (hR : 0 ≤ R) :
      Summable (fun n : ℕ => R ^ n * q ^ (n * n)) := by
    have ht : Filter.Tendsto (fun n : ℕ => R * q ^ n)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0.le hq).const_mul R
    have he : ∀ᶠ n : ℕ in Filter.atTop, R * q ^ n < (1 / 2 : ℝ) :=
      ht.eventually (Iio_mem_nhds (by norm_num))
    apply (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).of_norm_bounded_eventually_nat
    filter_upwards [he] with n hn
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (pow_nonneg hR _) (pow_nonneg hq0.le _)),
      pow_mul, ← mul_pow]
    exact pow_le_pow_left₀ (mul_nonneg hR (pow_nonneg hq0.le _)) hn.le _
  have hqc : ‖(q : ℂ)‖ = q := by
    simp [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq0]
  constructor
  · intro a
    let R : ℝ := ‖a‖ + 1
    have hR : 0 ≤ R := by dsimp [R]; positivity
    have hd : DifferentiableOn ℂ (ch13Partial (q : ℂ))
        (Metric.ball (0 : ℂ) R) := by
      unfold ch13Partial
      apply Complex.differentiableOn_tsum_of_summable_norm (hnorm R hR)
      · intro n
        exact ((differentiable_id.pow n).mul_const ((q : ℂ) ^ (n * n))).differentiableOn
      · exact Metric.isOpen_ball
      · intro n w hw
        have hw' : ‖w‖ ≤ R := by
          have hh := Metric.mem_ball.mp hw
          rw [dist_zero_right] at hh
          exact hh.le
        rw [norm_mul, norm_pow, norm_pow, hqc]
        exact mul_le_mul_of_nonneg_right
          (pow_le_pow_left₀ (norm_nonneg _) hw' _) (pow_nonneg hq0.le _)
    apply hd.differentiableAt
    apply Metric.isOpen_ball.mem_nhds
    rw [Metric.mem_ball, dist_zero_right]
    dsimp [R]
    linarith
  · intro a
    apply (hnorm ‖a‖ (norm_nonneg _)).of_norm_bounded
    intro n
    rw [norm_mul, norm_pow, norm_pow, hqc]
