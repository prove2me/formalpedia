-- Prove2me | solution 1 for SubdetDiameter.Gauss.numeric_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T11:39:09.51392+00:00
-- url     : https://prove2.me/submissions/8e9d0208-f14d-43d6-8da6-09720b41d773

import Mathlib
import Definitions.hex_58.hex_c5.Def_Hirsch_model
import Definitions.hex_89.hex_1a.Def_SubdetDiameter_Polytope_model
open scoped RealInnerProductSpace
open MeasureTheory ProbabilityTheory
namespace SubdetDiameter.Gauss.Aux_numeric_bound
lemma succ_pow_le (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ n ≤ Real.exp 1 * (n : ℝ) ^ n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have h1 : (n : ℝ) + 1 = n * (1 / n + 1) := by field_simp; ring
  have h2 : 1 / (n : ℝ) + 1 ≤ Real.exp (1 / n) := Real.add_one_le_exp _
  have h3 : (1 / (n : ℝ) + 1) ^ n ≤ Real.exp (1 / n) ^ n :=
    pow_le_pow_left₀ (by positivity) h2 n
  have h4 : Real.exp (1 / (n : ℝ)) ^ n = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; congr 1; field_simp
  rw [h1, mul_pow, mul_comm (Real.exp 1)]
  exact mul_le_mul_of_nonneg_left (h3.trans h4.le) (by positivity)
lemma succ_pow_two_le (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) + 1) ^ (2 * n) ≤ 7.39 * (n : ℝ) ^ (2 * n) := by
  have h := succ_pow_le n hn
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have he0 : 0 < Real.exp 1 := Real.exp_pos 1
  have hsq : (((n : ℝ) + 1) ^ n) ^ 2 ≤ (Real.exp 1 * (n : ℝ) ^ n) ^ 2 :=
    pow_le_pow_left₀ (by positivity) h 2
  rw [pow_mul', pow_mul' (n : ℝ)]
  rw [mul_pow] at hsq
  have hnn : 0 ≤ ((n : ℝ) ^ n) ^ 2 := by positivity
  have : Real.exp 1 ^ 2 ≤ 7.39 := by nlinarith
  nlinarith
lemma nat_ineq (n : ℕ) (hn : 1 ≤ n) :
    (4985 : ℝ) ^ n * (n : ℝ) ^ (2 * n) < 64 * 256 ^ n * ((n.factorial : ℝ)) ^ 8 := by
  rcases Nat.lt_or_ge n 2 with h | h
  · obtain rfl : n = 1 := by omega
    norm_num
  induction n, h using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ k hk ih =>
    have ih := ih (by omega)
    have hk1 : 1 ≤ k := by omega
    have hb := succ_pow_two_le k hk1
    push_cast
    have hk3 : (3 : ℝ) ≤ (k : ℝ) + 1 := by
      have : (2 : ℝ) ≤ k := by exact_mod_cast hk
      linarith
    have h6 : (729 : ℝ) ≤ ((k : ℝ) + 1) ^ 6 := by
      have := pow_le_pow_left₀ (by norm_num) hk3 6
      norm_num at this ⊢; linarith
    rw [Nat.factorial_succ]; push_cast
    have e1 : (4985 : ℝ) ^ (k + 1) * ((k : ℝ) + 1) ^ (2 * (k + 1)) =
        4985 * ((k : ℝ) + 1) ^ 2 * (((k : ℝ) + 1) ^ (2 * k) * 4985 ^ k) := by
      rw [show 2 * (k + 1) = 2 * k + 2 by ring, pow_add, pow_succ]; ring
    have e2 : (64 : ℝ) * 256 ^ (k + 1) * (((k : ℝ) + 1) * (k.factorial : ℝ)) ^ 8 =
        256 * ((k : ℝ) + 1) ^ 8 * (64 * 256 ^ k * (k.factorial : ℝ) ^ 8) := by
      rw [pow_succ, mul_pow]; ring
    rw [e1, e2]
    set A := (64 : ℝ) * 256 ^ k * (k.factorial : ℝ) ^ 8 with hA
    have hApos : 0 < A := by positivity
    have hB : ((k : ℝ) + 1) ^ (2 * k) * 4985 ^ k ≤ 7.39 * A := by
      have : ((k : ℝ) + 1) ^ (2 * k) * 4985 ^ k ≤ 7.39 * ((k : ℝ) ^ (2 * k) * 4985 ^ k) := by
        have := mul_le_mul_of_nonneg_right hb (by positivity : (0 : ℝ) ≤ 4985 ^ k)
        linarith
      have h2 : (k : ℝ) ^ (2 * k) * 4985 ^ k < A := by rw [mul_comm]; exact ih
      linarith
    have hsq : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ 2 := by positivity
    have h8 : ((k : ℝ) + 1) ^ 8 = ((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 6 := by ring
    rw [h8]
    have hpos2 : 0 < ((k : ℝ) + 1) ^ 2 := by positivity
    calc 4985 * ((k : ℝ) + 1) ^ 2 * (((k : ℝ) + 1) ^ (2 * k) * 4985 ^ k)
        ≤ 4985 * ((k : ℝ) + 1) ^ 2 * (7.39 * A) := by gcongr
      _ < 256 * (((k : ℝ) + 1) ^ 2 * ((k : ℝ) + 1) ^ 6) * A := by
        have : 4985 * 7.39 < 256 * ((k : ℝ) + 1) ^ 6 := by nlinarith
        nlinarith [mul_lt_mul_of_pos_right this (mul_pos hpos2 hApos)]
lemma key_ineq (n : ℕ) (hn : 1 ≤ n) (d : ℝ) (hd : 1 ≤ d) :
    (2 * Real.pi * Real.exp 1) ^ (3 * n) * (n : ℝ) ^ (6 * n) * d ^ (6 * n) <
      64 * 2 ^ (8 * n) * ((n.factorial : ℝ)) ^ 8 * (n : ℝ) ^ (4 * n) * d ^ (8 * n) := by
  have hq : 2 * Real.pi * Real.exp 1 < 17.08 := by
    have hp := Real.pi_lt_d4; have he := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos 1, Real.pi_pos, mul_lt_mul'' hp he Real.pi_pos.le (Real.exp_pos 1).le]
  have hq0 : 0 < 2 * Real.pi * Real.exp 1 := by positivity
  have hq3 : (2 * Real.pi * Real.exp 1) ^ 3 < 4985 := by
    have := pow_lt_pow_left₀ hq hq0.le (by norm_num : (3:ℕ) ≠ 0); norm_num at this ⊢; linarith
  have h1 : (2 * Real.pi * Real.exp 1) ^ (3 * n) ≤ (4985 : ℝ) ^ n := by
    rw [pow_mul]; exact pow_le_pow_left₀ (by positivity) hq3.le n
  have hN := nat_ineq n hn
  have hd6 : d ^ (6 * n) ≤ d ^ (8 * n) := pow_le_pow_right₀ hd (by omega)
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have e6 : (n : ℝ) ^ (6 * n) = (n : ℝ) ^ (2 * n) * (n : ℝ) ^ (4 * n) := by
    rw [← pow_add]; congr 1; ring
  have e8 : (2 : ℝ) ^ (8 * n) = 256 ^ n := by rw [pow_mul]; norm_num
  rw [e6, e8]
  have hp4 : 0 < (n : ℝ) ^ (4 * n) := by positivity
  have hpd : 0 < d ^ (6 * n) := by positivity
  calc (2 * Real.pi * Real.exp 1) ^ (3 * n) * ((n : ℝ) ^ (2 * n) * (n : ℝ) ^ (4 * n)) * d ^ (6 * n)
      ≤ (4985 : ℝ) ^ n * ((n : ℝ) ^ (2 * n) * (n : ℝ) ^ (4 * n)) * d ^ (6 * n) := by gcongr
    _ = ((4985 : ℝ) ^ n * (n : ℝ) ^ (2 * n)) * ((n : ℝ) ^ (4 * n) * d ^ (6 * n)) := by ring
    _ < (64 * 256 ^ n * ((n.factorial : ℝ)) ^ 8) * ((n : ℝ) ^ (4 * n) * d ^ (6 * n)) := by
        gcongr
    _ ≤ (64 * 256 ^ n * ((n.factorial : ℝ)) ^ 8) * ((n : ℝ) ^ (4 * n) * d ^ (8 * n)) := by
        gcongr
    _ = 64 * 256 ^ n * ((n.factorial : ℝ)) ^ 8 * (n : ℝ) ^ (4 * n) * d ^ (8 * n) := by ring
end SubdetDiameter.Gauss.Aux_numeric_bound
open SubdetDiameter.Gauss.Aux_numeric_bound in
theorem solution (n Δ : ℕ) (hn : 1 ≤ n) (hΔ : 1 ≤ Δ) :
    1 / 2 < (1 + Real.sqrt (2 / Real.pi) / ((Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2))) ^
        (⌊Real.sqrt (2 * Real.pi) * (Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2) *
          Real.log (2 ^ n * (n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2) * (Δ : ℝ) ^ n)⌋₊ + 1) *
      (1 / (Real.sqrt (2 * Real.pi * Real.exp 1) ^ n * ((n : ℝ) * Δ) ^ n)) := by
  have hnr : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have hdr : (1 : ℝ) ≤ Δ := by exact_mod_cast hΔ
  set c : ℝ := (Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2) with hc
  have hc1 : 1 ≤ c := by
    have h1 : (1 : ℝ) ≤ (Δ : ℝ) ^ 2 := one_le_pow₀ hdr
    have h2 : (1 : ℝ) ≤ (n : ℝ) ^ ((5 : ℝ) / 2) := Real.one_le_rpow hnr (by norm_num)
    nlinarith
  set X : ℝ := 2 ^ n * (n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2) * (Δ : ℝ) ^ n with hX
  have hX1 : 1 ≤ X := by
    have a1 : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    have a2 : (1 : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero n)
    have a3 : (1 : ℝ) ≤ (n : ℝ) ^ ((n : ℝ) / 2) := Real.one_le_rpow hnr (by positivity)
    have a4 : (1 : ℝ) ≤ (Δ : ℝ) ^ n := one_le_pow₀ hdr
    have b1 : (1 : ℝ) ≤ 2 ^ n * (n.factorial : ℝ) := by nlinarith
    have b2 : (1 : ℝ) ≤ 2 ^ n * (n.factorial : ℝ) * (n : ℝ) ^ ((n : ℝ) / 2) := by nlinarith
    nlinarith
  have hX0 : 0 < X := by linarith
  set L := Real.log X with hL
  have hL0 : 0 ≤ L := Real.log_nonneg hX1
  set a : ℝ := Real.sqrt (2 / Real.pi) / c with ha
  have hs1 : Real.sqrt (2 / Real.pi) ≤ 1 := by
    rw [Real.sqrt_le_one]
    rw [div_le_one Real.pi_pos]; linarith [Real.pi_gt_three]
  have ha0 : 0 ≤ a := by positivity
  have ha1 : a ≤ 1 := by
    rw [ha, div_le_one (by linarith)]; linarith
  set K : ℝ := Real.sqrt (2 * Real.pi) * (Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2) * L with hK
  have hK0 : 0 ≤ K := by positivity
  have hsq : Real.sqrt (2 / Real.pi) * Real.sqrt (2 * Real.pi) = 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show 2 / Real.pi * (2 * Real.pi) = 2 ^ 2 by field_simp]
    exact Real.sqrt_sq (by norm_num)
  have haK : a * K = 2 * L := by
    have hc0 : (0:ℝ) < (Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2) := by positivity
    rw [ha, hK, div_mul_eq_mul_div, div_eq_iff (by positivity), hc]
    linear_combination ((Δ : ℝ) ^ 2 * (n : ℝ) ^ ((5 : ℝ) / 2) * L) * hsq
  set J : ℕ := ⌊K⌋₊ + 1 with hJ
  have hKJ : K ≤ (J : ℝ) := by
    rw [hJ]; push_cast; exact (Nat.lt_floor_add_one K).le
  have h1 : (1 + a) ^ K ≤ (1 + a) ^ J := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hKJ
  have h2 : (2 : ℝ) ^ a ≤ 1 + a := by
    have := rpow_one_add_le_one_add_mul_self (s := 1) (by norm_num) ha0 ha1
    norm_num at this; linarith
  have h3 : ((2 : ℝ) ^ a) ^ K ≤ (1 + a) ^ K :=
    Real.rpow_le_rpow (by positivity) h2 hK0
  have h4 : ((2 : ℝ) ^ a) ^ K = X ^ (2 * Real.log 2) := by
    rw [← Real.rpow_mul (by norm_num), haK, Real.rpow_def_of_pos (by norm_num),
      Real.rpow_def_of_pos hX0, hL]
    ring_nf
  have hlog2 : (4 : ℝ) / 3 ≤ 2 * Real.log 2 := by
    have := Real.log_two_gt_d9; norm_num at this; linarith
  have h6 : X ^ ((4 : ℝ) / 3) ≤ X ^ (2 * Real.log 2) :=
    Real.rpow_le_rpow_of_exponent_le hX1 hlog2
  have hmain : X ^ ((4 : ℝ) / 3) ≤ (1 + a) ^ J := by
    calc X ^ ((4 : ℝ) / 3) ≤ X ^ (2 * Real.log 2) := h6
      _ = ((2 : ℝ) ^ a) ^ K := h4.symm
      _ ≤ (1 + a) ^ K := h3
      _ ≤ (1 + a) ^ J := h1
  set D : ℝ := Real.sqrt (2 * Real.pi * Real.exp 1) ^ n * ((n : ℝ) * Δ) ^ n with hD
  have hD0 : 0 < D := by positivity
  suffices hY : 1 / 2 * D < X ^ ((4 : ℝ) / 3) by
    rw [mul_one_div, lt_div_iff₀ hD0]
    exact lt_of_lt_of_le hY hmain
  have hXr0 : 0 ≤ X ^ ((4 : ℝ) / 3) := by positivity
  rw [← pow_lt_pow_iff_left₀ (by positivity) hXr0 (by norm_num : (6:ℕ) ≠ 0)]
  have eX : (X ^ ((4 : ℝ) / 3)) ^ (6 : ℕ) = X ^ (8 : ℕ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hX0.le, ← Real.rpow_natCast]; norm_num
  have enr : ((n : ℝ) ^ ((n : ℝ) / 2)) ^ (8 : ℕ) = (n : ℝ) ^ (4 * n) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), ← Real.rpow_natCast]
    congr 1; push_cast; ring
  have eD : (1 / 2 * D) ^ (6 : ℕ) =
      (2 * Real.pi * Real.exp 1) ^ (3 * n) * (n : ℝ) ^ (6 * n) * (Δ : ℝ) ^ (6 * n) / 64 := by
    rw [hD, mul_pow, mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
    have : Real.sqrt (2 * Real.pi * Real.exp 1) ^ (n * 6) = (2 * Real.pi * Real.exp 1) ^ (3 * n) := by
      rw [show n * 6 = 2 * (3 * n) by ring, pow_mul, Real.sq_sqrt (by positivity)]
    rw [this, show n * 6 = 6 * n by ring]; ring
  have eX8 : X ^ (8 : ℕ) = 2 ^ (8 * n) * ((n.factorial : ℝ)) ^ 8 * (n : ℝ) ^ (4 * n) *
      (Δ : ℝ) ^ (8 * n) := by
    rw [hX, mul_pow, mul_pow, mul_pow, enr, ← pow_mul, ← pow_mul, mul_comm n 8]
  rw [eX, eD, eX8]
  have := key_ineq n hn Δ hdr
  rw [div_lt_iff₀ (by norm_num)]
  linarith
