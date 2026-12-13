-- Prove2me | solution 1 for ElliottHalberstam.norm_LSeries_one_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:21:53.025174+00:00
-- url     : https://prove2.me/submissions/62170b33-c8de-461b-ba0f-c4622512156b

import Mathlib
import Definitions.hex_89.hex_bb.Def_EH_DirichletSeriesBounds
import Theorems.hex_7e.hex_b5.Thm_ElliottHalberstam_norm_sum_cpow_tail_le

open Finset
open ElliottHalberstam
variable {q : ℕ} [NeZero q]
theorem solution {s : ℂ} (hs : 1 ≤ s.re) (hs1 : s ≠ 1) :
    ‖LSeries 1 s‖ ≤ 2 / ‖s - 1‖ + 6 * (1 + Real.log ‖s‖) := by
  have hsn : 1 ≤ ‖s‖ := hs.trans ((le_abs_self _).trans (Complex.abs_re_le_norm s))
  set N : ℕ := ⌈(2 * ‖s‖) ^ 2⌉₊ with hN
  have hNle : (2 * ‖s‖) ^ 2 ≤ N := Nat.le_ceil _
  have hNlt : (N : ℝ) < (2 * ‖s‖) ^ 2 + 1 := Nat.ceil_lt_add_one (by positivity)
  have hN1' : (1 : ℝ) ≤ N := by nlinarith
  have hN1 : 1 ≤ N := by exact_mod_cast hN1'
  have hsqrt : 2 * ‖s‖ ≤ √(N : ℝ) := Real.le_sqrt_of_sq_le hNle
  have hsN : 0 < √(N : ℝ) := Real.sqrt_pos.2 (by linarith)
  have hterm : ∀ n : ℕ, n ≠ 0 → LSeries.term 1 s n = (n : ℂ) ^ (-s) := fun n hn ↦ by
    rw [LSeries.term_def, if_neg hn, Pi.one_apply, Complex.cpow_neg, one_div]
  have hhead : ∑ n ∈ range (N + 1), ‖LSeries.term 1 s n‖ ≤ 1 + Real.log N := by
    rw [sum_range_succ', LSeries.term_zero, norm_zero, add_zero]
    calc ∑ i ∈ range N, ‖LSeries.term 1 s (i + 1)‖ ≤ ∑ i ∈ range N, ((i : ℝ) + 1)⁻¹ := by
          refine sum_le_sum fun i _ ↦ ?_
          have hi1 : (1 : ℝ) ≤ (i : ℝ) + 1 := by have : (0 : ℝ) ≤ i := Nat.cast_nonneg i; linarith
          rw [hterm _ (Nat.succ_ne_zero i), ← Real.rpow_neg_one]
          have : ((i + 1 : ℕ) : ℂ) = (((i : ℝ) + 1 : ℝ) : ℂ) := by push_cast; ring
          rw [this, Complex.norm_cpow_eq_rpow_re_of_pos (by linarith), Complex.neg_re]
          exact Real.rpow_le_rpow_of_exponent_le hi1 (by linarith)
      _ = (harmonic N : ℝ) := by simp [harmonic]
      _ ≤ 1 + Real.log N := harmonic_le_one_add_log N
  have hlogN : Real.log N ≤ 4 + 2 * Real.log ‖s‖ := by
    have h1 : (N : ℝ) ≤ 5 * ‖s‖ ^ 2 := by nlinarith
    have h2 : Real.log N ≤ Real.log (5 * ‖s‖ ^ 2) := Real.log_le_log (by linarith) h1
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow] at h2
    have h5 : Real.log 5 ≤ 4 := by
      have := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 5 by norm_num); linarith
    push_cast at h2; linarith
  have hlog0 := Real.log_nonneg hsn
  have hs10 : 0 ≤ 2 / ‖s - 1‖ := by positivity
  have hpart : ∀ M, ‖∑ n ∈ range M, LSeries.term 1 s n‖
      ≤ 2 / ‖s - 1‖ + 6 * (1 + Real.log ‖s‖) := by
    intro M
    by_cases hM : M ≤ N + 1
    · calc ‖∑ n ∈ range M, LSeries.term 1 s n‖ ≤ ∑ n ∈ range M, ‖LSeries.term 1 s n‖ :=
            norm_sum_le _ _
        _ ≤ ∑ n ∈ range (N + 1), ‖LSeries.term 1 s n‖ :=
            sum_le_sum_of_subset_of_nonneg (range_mono hM) (fun _ _ _ ↦ norm_nonneg _)
        _ ≤ 2 / ‖s - 1‖ + 6 * (1 + Real.log ‖s‖) := by linarith
    · rw [not_le] at hM
      rw [range_eq_Ico, ← sum_Ico_consecutive _ (Nat.zero_le (N + 1)) hM.le]
      have h1 : ‖∑ n ∈ Ico 0 (N + 1), LSeries.term 1 s n‖ ≤ 1 + Real.log N := by
        rw [← range_eq_Ico]; exact (norm_sum_le _ _).trans hhead
      have hcongr : ∑ n ∈ Ico (N + 1) M, LSeries.term 1 s n
          = ∑ n ∈ Ico (N + 1) M, (n : ℂ) ^ (-s) :=
        sum_congr rfl fun n hn ↦ hterm n (by have := (mem_Ico.1 hn).1; omega)
      have h2 := norm_sum_cpow_tail_le hs hs1 hN1 hM.le
      rw [← hcongr] at h2
      have h3 : ‖s‖ * (2 / √(N : ℝ)) ≤ 1 := by
        rw [← mul_div_assoc, div_le_iff₀ hsN]; linarith
      refine (norm_add_le _ _).trans ?_
      linarith
  by_cases hsum : Summable (LSeries.term 1 s)
  · exact le_of_tendsto' hsum.hasSum.tendsto_sum_nat.norm hpart
  · rw [LSeries, tsum_eq_zero_of_not_summable hsum, norm_zero]; positivity
