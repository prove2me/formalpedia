-- Prove2me | solution 1 for SuperaddPerm.remark_4_14
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:47:29.456845+00:00
-- url     : https://prove2.me/submissions/fd729bda-9c56-4bf5-b19f-1b0ee3ae5053

import Definitions.hex_8f.hex_d9.Def_SuperaddPerm_Numerics

set_option autoImplicit false

open SuperaddPerm

/-- Numerator of the rational number inside the ceiling in the definition of `NNA`. -/
private def Anum : ℕ := 1529673402 * 680695 * 100088497 ^ 38024 * 151 ^ 8 * 714917836 ^ 9

/-- Denominator of the rational number inside the ceiling in the definition of `NNA`. -/
private def Bden : ℕ := 88497 ^ 38024

/-- Lower bound `5.421 · 10^116216` for `N_NA`. -/
private def Lb : ℕ := 5421 * 10 ^ 116213

/-- Upper bound `5.4217 · 10^116216` for `N_NA`. -/
private def Ub : ℕ := 54217 * 10 ^ 116212

private lemma Bden_pos : (0 : ℚ) < (Bden : ℚ) := by
  have : 0 < Bden := by unfold Bden; positivity
  exact_mod_cast this

private lemma q_eq :
    (1529673402 * 680695 * (100088497 / 88497 : ℚ) ^ 38024 * 151 ^ 8 * 714917836 ^ 9 : ℚ) =
      (Anum : ℚ) / (Bden : ℚ) := by
  have key : ∀ (x y z u w v : ℚ) (n : ℕ), u ≠ 0 →
      x * y * (z / u) ^ n * w * v = x * y * z ^ n * w * v / u ^ n := by
    intro x y z u w v n hu
    rw [div_pow]
    field_simp
  rw [key _ _ _ _ _ _ _ (by norm_num)]
  unfold Anum Bden
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow,
    Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat, Nat.cast_ofNat,
    Nat.cast_ofNat, Nat.cast_ofNat]

private lemma NNA_eq : NNA = 1 + ⌈(Anum : ℚ) / (Bden : ℚ)⌉₊ := by
  unfold NNA
  rw [q_eq]

private lemma ceil_lo : Lb - 2 < ⌈(Anum : ℚ) / (Bden : ℚ)⌉₊ := by
  rw [Nat.lt_ceil, lt_div_iff₀ Bden_pos]
  have h : (Lb - 2) * Bden < Anum := by
    unfold Lb Bden Anum
    decide +kernel
  rw [← Nat.cast_mul]
  exact Nat.cast_lt.mpr h

private lemma ceil_hi : ⌈(Anum : ℚ) / (Bden : ℚ)⌉₊ ≤ Ub - 1 := by
  rw [Nat.ceil_le, div_le_iff₀ Bden_pos]
  have h : Anum ≤ (Ub - 1) * Bden := by
    unfold Ub Bden Anum
    decide +kernel
  rw [← Nat.cast_mul]
  exact Nat.cast_le.mpr h

private lemma NNA_bounds : ∃ c : ℕ, NNA = 1 + c ∧ Lb - 2 < c ∧ c ≤ Ub - 1 :=
  ⟨_, NNA_eq, ceil_lo, ceil_hi⟩

private lemma rpow_lo : (10 : ℝ) ^ ((367 : ℝ) / 500) < 5421 / 1000 := by
  apply lt_of_pow_lt_pow_left₀ 500 (by norm_num)
  conv_lhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [show (367 : ℝ) / 500 * ((500 : ℕ) : ℝ) = ((367 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
    div_pow, lt_div_iff₀ (by positivity)]
  have h : 10 ^ 367 * 1000 ^ 500 < (5421 : ℕ) ^ 500 := by decide +kernel
  exact_mod_cast h

private lemma rpow_hi : (5422 / 1000 : ℝ) < (10 : ℝ) ^ ((7343 : ℝ) / 10000) := by
  apply lt_of_pow_lt_pow_left₀ 10000 (by positivity)
  conv_rhs => rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
  rw [show (7343 : ℝ) / 10000 * ((10000 : ℕ) : ℝ) = ((7343 : ℕ) : ℝ) by norm_num,
    Real.rpow_natCast, div_pow, div_lt_iff₀ (by positivity)]
  have h : (5422 : ℕ) ^ 10000 < 10 ^ 7343 * 1000 ^ 10000 := by decide +kernel
  exact_mod_cast h

private lemma pow10_split (a : ℕ) (b : ℕ) : (10 : ℝ) ^ (a + b) = (10 : ℝ) ^ a * (10 : ℝ) ^ b :=
  pow_add _ _ _

theorem solution :
    (116216.7340 : ℝ) < Real.logb 10 NNA ∧ Real.logb 10 NNA < 116216.7343 ∧
    (Nat.digits 10 NNA).length = 116217 ∧ NNA ≤ 5422 * 10 ^ 116213 ∧
    (Nat.digits 10 (1460730375 * (NNA - 1))).length = 116226 ∧
    1460730375 * (NNA - 1) ≤ 7920 * 10 ^ 116222 := by
  obtain ⟨c, hN, c_lo, c_hi⟩ := NNA_bounds
  have hLb : 2 < Lb := by unfold Lb; decide +kernel
  have hNpos' : 0 < NNA := by omega
  have hNpos : (0 : ℝ) < (NNA : ℝ) := by exact_mod_cast hNpos'
  have hc : NNA - 1 = c := by omega
  have hlo : Lb ≤ NNA := by omega
  have hhi : NNA ≤ Ub := by omega
  have hlo_real : (5421 : ℝ) * (10 : ℝ) ^ 116213 ≤ (NNA : ℝ) := by
    have h := Nat.cast_le (α := ℝ) |>.mpr hlo
    unfold Lb at h
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  have hhi_real : (NNA : ℝ) ≤ (54217 : ℝ) * (10 : ℝ) ^ 116212 := by
    have h := Nat.cast_le (α := ℝ) |>.mpr hhi
    unfold Ub at h
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_ofNat] at h
    exact h
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- `10^116216.7340 < N_NA`
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hNpos]
    have e : (116216.7340 : ℝ) = ((116216 : ℕ) : ℝ) + (367 : ℝ) / 500 := by norm_num
    rw [e, Real.rpow_add (by norm_num), Real.rpow_natCast]
    have h3 : (10 : ℝ) ^ (116216 : ℕ) = (10 : ℝ) ^ 116213 * 1000 := by
      rw [show (116216 : ℕ) = 116213 + 3 from rfl, pow10_split]
      norm_num
    rw [h3]
    have ht : (0 : ℝ) < (10 : ℝ) ^ 116213 := by positivity
    revert ht hlo_real
    generalize (10 : ℝ) ^ 116213 = t
    intro hlo_real ht
    calc t * 1000 * (10 : ℝ) ^ ((367 : ℝ) / 500) < t * 1000 * (5421 / 1000) := by
          apply mul_lt_mul_of_pos_left rpow_lo
          positivity
      _ = 5421 * t := by ring
      _ ≤ NNA := hlo_real
  · -- `N_NA < 10^116216.7343`
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) hNpos]
    have e : (116216.7343 : ℝ) = ((116216 : ℕ) : ℝ) + (7343 : ℝ) / 10000 := by norm_num
    rw [e, Real.rpow_add (by norm_num), Real.rpow_natCast]
    have h3 : (10 : ℝ) ^ (116216 : ℕ) = (10 : ℝ) ^ 116212 * 10000 := by
      rw [show (116216 : ℕ) = 116212 + 4 from rfl, pow10_split]
      norm_num
    rw [h3]
    have ht : (0 : ℝ) < (10 : ℝ) ^ 116212 := by positivity
    revert ht hhi_real
    generalize (10 : ℝ) ^ 116212 = t
    intro hhi_real ht
    calc (NNA : ℝ) ≤ 54217 * t := hhi_real
      _ < t * 10000 * (5422 / 1000) := by
          have e2 : t * 10000 * (5422 / 1000) = 54220 * t := by ring
          rw [e2]
          exact mul_lt_mul_of_pos_right (by norm_num) ht
      _ < t * 10000 * (10 : ℝ) ^ ((7343 : ℝ) / 10000) := by
          apply mul_lt_mul_of_pos_left rpow_hi
          positivity
  · -- number of digits of `N_NA`
    rw [Nat.length_digits 10 NNA (by norm_num) (by omega)]
    suffices h : Nat.log 10 NNA = 116216 by omega
    rw [Nat.log_eq_iff (by norm_num)]
    constructor
    · have h1 : 10 ^ 116216 ≤ Lb := by unfold Lb; decide +kernel
      exact h1.trans hlo
    · have h1 : Ub < 10 ^ (116216 + 1) := by unfold Ub; decide +kernel
      exact lt_of_le_of_lt hhi h1
  · have h1 : Ub ≤ 5422 * 10 ^ 116213 := by unfold Ub; decide +kernel
    exact hhi.trans h1
  · -- number of digits of the input dimension
    rw [hc]
    rw [Nat.length_digits 10 _ (by norm_num) (Nat.mul_ne_zero (by norm_num) (by omega))]
    suffices h : Nat.log 10 (1460730375 * c) = 116225 by omega
    rw [Nat.log_eq_iff (by norm_num)]
    constructor
    · have h1 : 10 ^ 116225 ≤ 1460730375 * (Lb - 1) := by unfold Lb; decide +kernel
      have h2 : Lb - 1 ≤ c := by omega
      exact h1.trans (Nat.mul_le_mul_left _ h2)
    · have h1 : 1460730375 * (Ub - 1) < 10 ^ (116225 + 1) := by unfold Ub; decide +kernel
      exact lt_of_le_of_lt (Nat.mul_le_mul_left _ c_hi) h1
  · rw [hc]
    have h1 : 1460730375 * (Ub - 1) ≤ 7920 * 10 ^ 116222 := by unfold Ub; decide +kernel
    exact (Nat.mul_le_mul_left _ c_hi).trans h1
