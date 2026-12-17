-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a079555
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:32:04.990418+00:00
-- url     : https://prove2.me/submissions/8a0177ed-5f05-4452-8ca7-b3e05dc4f11a

import Mathlib

set_option autoImplicit false

-- Problem: OEIS A079555 (Schulte's series for ∏ (1 + 2^-k))
-- Credit: @SulkBash
-- `T N n = c n ∏_{j<n} (1 - 2^{-(N-j)})` obeys q-Pascal, so `∏_{k≤N} (1 + 2^-k) = ∑ T N n`; Tannery gives `∑ c n`.

open Finset Filter Topology

namespace A079555

noncomputable def c (n : ℕ) : ℝ := 1 / ∏ i ∈ Icc 2 n, ((2 : ℝ) ^ i - 1)

lemma c_pos (n : ℕ) : 0 < c n :=
  one_div_pos.2 (prod_pos fun i hi => sub_pos.2 (one_lt_pow₀ (by norm_num) (by
    have := (mem_Icc.1 hi).1; omega)))

lemma c_succ (n : ℕ) : c (n + 1) * (2 ^ (n + 1) - 1) = c n := by
  rcases n with _ | n
  · norm_num [c]
  have := one_div_pos.1 (c_pos (n + 1))
  have : (1 : ℝ) < 2 ^ (n + 1 + 1) := one_lt_pow₀ (by norm_num) (by omega)
  rw [c, c, prod_Icc_succ_top (by omega : 2 ≤ n + 2)]
  field_simp
  exact div_self (by linarith)

lemma c_le (n : ℕ) : c n ≤ 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [c]
  | succ n ih =>
    rcases n with _ | n
    · norm_num [c]
    have := c_succ (n + 1)
    have := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (Nat.le_add_left 2 n)
    have := c_pos (n + 2)
    rw [pow_succ]
    nlinarith

noncomputable def T (N n : ℕ) : ℝ := c n * ∏ j ∈ range n, (1 - (1 / 2 : ℝ) ^ (N - j))

lemma T_big (N : ℕ) {n : ℕ} (h : N < n) : T N n = 0 := by
  rw [T, prod_eq_zero (mem_range.2 h) (by simp), mul_zero]

lemma T_succ (N n : ℕ) : T (N + 1) (n + 1) = T N (n + 1) + (1 / 2 : ℝ) ^ (N + 1) * T N n := by
  rw [T, T, T, prod_range_succ', prod_range_succ]
  have hsh : ∀ j, N + 1 - (j + 1) = N - j := by omega
  simp only [hsh, Nat.sub_zero]
  have hc := c_succ n
  by_cases hn : n ≤ N
  · obtain ⟨d, rfl⟩ : ∃ d, N = n + d := ⟨N - n, by omega⟩
    rw [Nat.add_sub_cancel_left, add_right_comm, pow_add, ← hc]
    have hx : (2 : ℝ) ^ (n + 1) * (1 / 2) ^ (n + 1) = 1 := by rw [← mul_pow]; norm_num
    linear_combination (-(c (n + 1) * (∏ j ∈ range n, (1 - (1 / 2 : ℝ) ^ (n + d - j))) *
      (1 / 2 : ℝ) ^ d)) * hx
  · rw [prod_eq_zero (i := N) (mem_range.2 (by omega)) (by simp)]
    ring

lemma prod_eq_sum (N : ℕ) :
    ∏ k ∈ Icc 1 N, (1 + (1 / 2 : ℝ) ^ k) = ∑ n ∈ range (N + 1), T N n := by
  induction N with
  | zero => simp [T, c]
  | succ N ih =>
    have h1 := sum_range_succ' (T N) (N + 1)
    rw [sum_range_succ, T_big N (by omega)] at h1
    rw [prod_Icc_succ_top (by omega), ih, sum_range_succ' (T (N + 1))]
    simp only [T_succ, sum_add_distrib, ← mul_sum]
    simp [T, c] at *
    linear_combination h1

end A079555

open A079555 in
theorem solution :
    Filter.Tendsto
      (fun N : ℕ => ∏ k ∈ Finset.Icc 1 N, (1 + (1 / 2 : ℝ) ^ k))
      Filter.atTop
      (nhds (2 + ∑' k : ℕ, (1 : ℝ) / ∏ i ∈ Finset.Icc 2 (k + 2), ((2 : ℝ) ^ i - 1))) := by
  have hg := (summable_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).mul_left 2
  have hs := Summable.of_nonneg_of_le (fun n => (c_pos n).le) c_le hg
  have hfun : (fun N : ℕ => ∏ k ∈ Icc 1 N, (1 + (1 / 2 : ℝ) ^ k)) = fun N => ∑' n, T N n := by
    funext N
    rw [prod_eq_sum, tsum_eq_sum (s := range (N + 1))]
    intro n hn
    exact T_big N (by simp at hn; omega)
  have heq : (2 + ∑' k : ℕ, (1 : ℝ) / ∏ i ∈ Icc 2 (k + 2), ((2 : ℝ) ^ i - 1)) = ∑' n, c n := by
    rw [hs.tsum_eq_zero_add, ((summable_nat_add_iff 1).2 hs).tsum_eq_zero_add]
    norm_num [c]
    ring
  rw [hfun, heq]
  refine tendsto_tsum_of_dominated_convergence hg (fun n => ?_) (.of_forall fun N n => ?_)
  · have := (tendsto_finsetProd (range n) fun j _ => ((tendsto_pow_atTop_nhds_zero_of_lt_one
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)).comp (tendsto_sub_atTop_nat j)).const_sub 1).const_mul (c n)
    simpa [T] using this
  · rw [Real.norm_eq_abs, T, abs_of_nonneg (mul_nonneg (c_pos n).le (prod_nonneg fun j _ =>
      sub_nonneg.2 (pow_le_one₀ (by norm_num) (by norm_num))))]
    exact (mul_le_of_le_one_right (c_pos n).le (prod_le_one (fun j _ => sub_nonneg.2
      (pow_le_one₀ (by norm_num) (by norm_num))) fun j _ => sub_le_self _ (by positivity))).trans (c_le n)
