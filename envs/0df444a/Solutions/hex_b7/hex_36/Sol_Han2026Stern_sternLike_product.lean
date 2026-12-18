-- Prove2me | solution 1 for Han2026Stern.sternLike_product
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:04:20.355408+00:00
-- url     : https://prove2.me/submissions/0122069c-5094-4eef-a286-c0231cd97a0b

import Theorems.hex_c9.hex_91.Thm_Han2026Stern_sternLike_rec

open Han2026Stern PowerSeries

private noncomputable def factor (k : ℕ) : PowerSeries ℤ :=
  1 - X ^ (2 ^ (k + 1)) - 2 * X ^ (3 * 2 ^ k)

private theorem factor_succ (k : ℕ) : factor (k + 1) = expand 2 (by decide) (factor k) := by
  simp only [factor, map_sub, map_one, map_mul, map_ofNat, map_pow, expand_X, ← pow_mul]
  rw [pow_succ' 2 (k + 1), pow_succ' 2 k, mul_left_comm 3 2]

theorem solution (K n : ℕ) (hn : n < 2 ^ K) :
    sternLike n = PowerSeries.coeff n
      (∏ k ∈ Finset.range K,
        (1 - PowerSeries.X ^ (2 ^ (k + 1)) - 2 * PowerSeries.X ^ (3 * 2 ^ k) : PowerSeries ℤ)) := by
  change sternLike n = coeff n (∏ k ∈ Finset.range K, factor k)
  induction K generalizing n with
  | zero =>
    have : n = 0 := by simpa using hn
    simp [this, sternLike_rec.1]
  | succ K ih =>
    rw [pow_succ] at hn
    rw [Finset.prod_range_succ']
    simp only [factor_succ, ← map_prod]
    rw [mul_comm]
    have f0 : factor 0 = 1 - X ^ 2 - (X ^ 3 + X ^ 3) := by simp [factor, two_mul]
    rw [f0, sub_mul, sub_mul, one_mul, add_mul]
    have h (k : ℕ) (hk : k ≤ n) := ih (k / 2) (by omega)
    simp only [map_sub, map_add, coeff_X_pow_mul', coeff_expand, Nat.dvd_iff_mod_eq_zero,
      ← h n le_rfl, ← h (n - 2) (by omega), ← h (n - 3) (by omega)]
    by_cases hz : n = 0
    · simp [hz]
    · rw [sternLike_rec.2 n (by omega)]
      split_ifs <;> omega
