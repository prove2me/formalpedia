-- Prove2me | solution 1 for Sublemma.OEIS.oeis_a076821
-- status  : ACCEPTED   (prove)
-- author  : @1-13rm0d
-- created : 2026-12-17T01:31:57.527764+00:00
-- url     : https://prove2.me/submissions/8df11405-b86e-4552-9c8d-12f683cbaae4

import Mathlib

set_option autoImplicit false

theorem solution :
    ¬ Summable (fun n : ℕ =>
      (1 : ℝ) / (((Nat.nth Nat.Prime (n + 1) - Nat.nth Nat.Prime n : ℕ) : ℝ) ^ 2)) := by
  intro hs
  set p := Nat.nth Nat.Prime
  have hp (n) : p n < p (n + 1) := Nat.nth_strictMono Nat.infinite_setOfPred_prime n.lt_succ_self
  simp only [Nat.cast_sub (hp _).le] at hs
  set S := max (∑' n, (1 : ℝ) / ((p (n + 1) : ℝ) - p n) ^ 2) 1
  have hS : 1 ≤ S := le_max_right _ _
  obtain ⟨N, hN⟩ := exists_nat_gt (16 ^ 8 * S ^ 3 + 10001)
  have hN1 : 10001 < N := by
    have : (0 : ℝ) ≤ 16 ^ 8 * S ^ 3 := by positivity
    exact_mod_cast (by linarith : (10001 : ℝ) < N)
  have hd (n) : (0 : ℝ) < p (n + 1) - p n := sub_pos.2 (by exact_mod_cast hp n)
  have h1 := Finset.sq_sum_div_le_sum_sq_div (Finset.range N) (fun _ => (1 : ℝ)) fun n _ => hd n
  have h2 := Finset.sq_sum_div_le_sum_sq_div (Finset.range N) (fun n => 1 / ((p (n + 1) : ℝ) - p n))
    (g := fun _ => 1) fun _ _ => one_pos
  have h3 := (hs.sum_le_tsum (Finset.range N) fun _ _ => by positivity).trans (le_max_left _ 1)
  have h4 : ∑ n ∈ Finset.range N, ((p (n + 1) : ℝ) - p n) ≤ p N := by
    rw [Finset.sum_range_sub (fun n => (p n : ℝ))]; simp
  have hA : 0 < ∑ n ∈ Finset.range N, ((p (n + 1) : ℝ) - p n) :=
    Finset.sum_pos (fun n _ => hd n) ⟨0, by simp; omega⟩
  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one, one_pow, div_one, div_pow] at h1 h2
  rw [div_le_iff₀ hA] at h1
  rw [div_le_iff₀ (by positivity)] at h2
  have h5 : (N : ℝ) ^ 3 ≤ p N ^ 2 * S := le_of_mul_le_mul_left (by
    nlinarith [pow_le_pow_left₀ (by positivity) h1 2, mul_le_mul (h2.trans
      (mul_le_mul_of_nonneg_right h3 N.cast_nonneg)) (pow_le_pow_left₀ hA.le h4 2) (sq_nonneg _)
      (by positivity)]) (by positivity : (0 : ℝ) < N)
  have hc := Chebyshev.pi_ge (p N - 1)
  have hpN : N + 2 ≤ p N := Nat.add_two_le_nth_prime N
  have hpR : (10003 : ℝ) ≤ p N := by exact_mod_cast (by omega : 10003 ≤ p N)
  rw [Nat.primeCounting_sub_one, Nat.primeCounting'_nth_eq] at hc
  push_cast [Nat.cast_sub (by omega : 1 ≤ p N)] at hc
  rw [sub_add_cancel, div_le_iff₀ (Real.log_pos (by linarith))] at hc
  set u := √√(p N : ℝ)
  have hu : u ^ 4 = p N := by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  have hu10 : 10 ≤ u := (Real.le_sqrt' (by norm_num)).2 <| (Real.le_sqrt' (by norm_num)).2 <| by norm_num; linarith
  have hl : Real.log (p N) ≤ 4 * u := by
    rw [← hu, Real.log_pow]; push_cast; linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < u)]
  have hl' := Real.log_le_log (by linarith) (by linarith : (p N : ℝ) - 1 ≤ p N)
  have h6 : u ^ 3 ≤ 16 * N := by
    by_contra! h
    nlinarith [mul_lt_mul_of_pos_right h (by positivity : 0 < u),
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num) hu10 3) (by positivity : 0 ≤ u),mul_nonneg (N.cast_nonneg : (0:ℝ) ≤ N) (sub_nonneg.2 (hl'.trans hl)),
      mul_le_mul_of_nonneg_left Real.log_two_gt_d9.le (by linarith : (0:ℝ) ≤ p N - 1)]
  have h7 := pow_le_pow_left₀ (by positivity) h5 3
  rw [← hu] at h7
  nlinarith [mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) h6 8) (by positivity : (0:ℝ) ≤ S ^ 3),
    mul_lt_mul_of_pos_left hN (by positivity : (0:ℝ) < N ^ 8)]
