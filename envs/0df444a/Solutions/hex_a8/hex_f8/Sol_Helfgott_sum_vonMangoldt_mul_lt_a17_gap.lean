-- Prove2me | solution 1 for Helfgott.sum_vonMangoldt_mul_lt_a17_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T05:53:44.436815+00:00
-- url     : https://prove2.me/submissions/a7abe43f-b75b-438a-ad1b-673c7ec407f2
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib
import Theorems.hex_47.hex_6c.Thm_Helfgott_psi_cert_gap
import Theorems.hex_9f.hex_3d.Thm_Helfgott_psi_b23_gap
open Finset
open scoped ArithmeticFunction.vonMangoldt

set_option maxHeartbeats 0


namespace HelfgottA17

theorem exp_23_le : Real.exp 23 ≤ 10 ^ 10 := by
  have h := Real.exp_one_lt_d9
  have e : Real.exp 23 = Real.exp 1 ^ 23 := by rw [← Real.exp_nat_mul]; norm_num
  rw [e]
  calc Real.exp 1 ^ 23 ≤ (2.7182818286 : ℝ) ^ 23 :=
        pow_le_pow_left₀ (Real.exp_pos 1).le h.le 23
    _ ≤ 10 ^ 10 := by norm_num

theorem psi_succ (n : ℕ) :
    Chebyshev.psi ((n + 1 : ℕ) : ℝ) = Chebyshev.psi (n : ℝ) + ArithmeticFunction.vonMangoldt (n + 1) := by
  rw [Chebyshev.psi, Chebyshev.psi, Nat.floor_natCast, Nat.floor_natCast,
    Finset.sum_Ioc_succ_top (Nat.zero_le n)]

theorem sqrt_ge {x c : ℝ} (hc : 0 ≤ c) (h : c ^ 2 ≤ x) : c ≤ √x := by
  calc c = √(c ^ 2) := (Real.sqrt_sq hc).symm
    _ ≤ √x := Real.sqrt_le_sqrt h

theorem sum_mul_eq (N : ℕ) :
    ∑ n ∈ Icc 1 N, (ArithmeticFunction.vonMangoldt n : ℝ) * n =
      N * Chebyshev.psi (N : ℝ) - ∑ n ∈ range N, Chebyshev.psi (n : ℝ) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_Icc_succ_top (by omega), ih, Finset.sum_range_succ, psi_succ]
    push_cast
    ring

theorem sum_range_cast (N : ℕ) : ∑ n ∈ range N, (n : ℝ) = N * (N - 1) / 2 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih]
    push_cast
    ring

theorem gap_le_small {n N : ℕ} (hn : n ≤ N) (h10 : (n : ℝ) ≤ 10 ^ 10) :
    (n : ℝ) - Chebyshev.psi n ≤ 1500 + 4 / 5 * √(N : ℝ) := by
  have hsN : √(n : ℝ) ≤ √(N : ℝ) := Real.sqrt_le_sqrt (by exact_mod_cast hn)
  have hs0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
  rcases lt_or_ge (n : ℝ) 1500 with h | h
  · have := Chebyshev.psi_nonneg (n : ℝ)
    linarith
  · have hc := (abs_le.1 (Helfgott.psi_cert_gap n h h10)).1
    linarith

theorem gap_le {n N : ℕ} (hn : n ≤ N) :
    (n : ℝ) - Chebyshev.psi n ≤ 1500 + 4 / 5 * √(N : ℝ) + 0.00020211 * n := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  rcases le_or_gt (n : ℝ) (10 ^ 10) with h | h
  · have := gap_le_small hn h
    linarith
  · have hb := (abs_lt.1 (Helfgott.psi_b23_gap n (exp_23_le.trans h.le))).1
    have hs0 : 0 ≤ √(N : ℝ) := Real.sqrt_nonneg _
    linarith

theorem sum_vonMangoldt_mul_lt_a17 {y : ℝ} (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * n < 1.0008 * y ^ 2 / 2 := by
  set N := ⌊y⌋₊ with hNdef
  have hN : 25000000 ≤ N := Nat.le_floor (by norm_num; linarith)
  have hNR : (25000000 : ℝ) ≤ N := by exact_mod_cast hN
  have hNy : (N : ℝ) ≤ y := Nat.floor_le (by linarith)
  have hN0 : (0 : ℝ) < N := by linarith
  have hy2 : (N : ℝ) * N ≤ y ^ 2 := by nlinarith
  set s := √(N : ℝ) with hsdef
  have hss : s * s = N := Real.mul_self_sqrt hN0.le
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hparts := sum_mul_eq N
  have hgauss := sum_range_cast N
  have hsplit : ∑ n ∈ range N, Chebyshev.psi (n : ℝ) =
      ∑ n ∈ range N, (n : ℝ) - ∑ n ∈ range N, ((n : ℝ) - Chebyshev.psi n) := by
    rw [Finset.sum_sub_distrib]; ring
  rw [hparts, hsplit, hgauss]
  rcases le_or_gt (N : ℝ) (10 ^ 10) with h | h
  · have hψ := (abs_le.1 (Helfgott.psi_cert_gap N (by linarith) h)).2
    have hgap : ∑ n ∈ range N, ((n : ℝ) - Chebyshev.psi n) ≤ N * (1500 + 4 / 5 * s) := by
      have := Finset.sum_le_card_nsmul (range N) (fun n : ℕ => (n : ℝ) - Chebyshev.psi n)
        (1500 + 4 / 5 * s) (fun n hn => gap_le_small (Finset.mem_range.1 hn).le
          (le_trans (by exact_mod_cast (Finset.mem_range.1 hn).le) h))
      simpa only [Finset.card_range, nsmul_eq_mul] using this
    have hs : 5000 ≤ s := sqrt_ge (by norm_num) (by norm_num; linarith)
    have hm : 5000 * s ≤ N := by nlinarith
    have hkey : (N : ℝ) * (1500.5 + 8 / 5 * s) < N * (0.0004 * N) :=
      mul_lt_mul_of_pos_left (by linarith) hN0
    have hψN : (N : ℝ) * Chebyshev.psi N ≤ N * (N + 4 / 5 * s) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0.le
    linarith
  · have hψ := (abs_lt.1 (Helfgott.psi_b23_gap N (exp_23_le.trans h.le))).2
    have hgap : ∑ n ∈ range N, ((n : ℝ) - Chebyshev.psi n) ≤
        N * (1500 + 4 / 5 * s) + 0.00020211 * (N * (N - 1) / 2) := by
      calc ∑ n ∈ range N, ((n : ℝ) - Chebyshev.psi n)
          ≤ ∑ n ∈ range N, ((1500 + 4 / 5 * s) + 0.00020211 * (n : ℝ)) :=
            Finset.sum_le_sum fun n hn => gap_le (Finset.mem_range.1 hn).le
        _ = N * (1500 + 4 / 5 * s) + 0.00020211 * (N * (N - 1) / 2) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_range_cast, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
    have hs : 100000 ≤ s := sqrt_ge (by norm_num) (by linarith)
    have hm : 100000 * s ≤ N := by nlinarith
    have hkey : (N : ℝ) * (1500.5 + 4 / 5 * s) < N * (0.000096835 * N) :=
      mul_lt_mul_of_pos_left (by linarith) hN0
    have hψN : (N : ℝ) * Chebyshev.psi N ≤ N * (N + 0.00020211 * N) :=
      mul_le_mul_of_nonneg_left (by linarith) hN0.le
    linarith

end HelfgottA17

theorem solution (y : ℝ) (hy : 2.5e7 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (ArithmeticFunction.vonMangoldt n : ℝ) * n < 1.0008 * y ^ 2 / 2 := by
  exact HelfgottA17.sum_vonMangoldt_mul_lt_a17 hy
