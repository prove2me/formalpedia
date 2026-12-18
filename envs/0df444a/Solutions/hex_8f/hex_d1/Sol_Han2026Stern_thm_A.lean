-- Prove2me | solution 1 for Han2026Stern.thm_A
-- status  : ACCEPTED   (prove)
-- author  : @N3thunt3r69
-- created : 2026-12-18T06:08:45.555847+00:00
-- url     : https://prove2.me/submissions/efdb4104-c0c7-4c44-a54e-3b6f057b91fa

import Theorems.hex_83.hex_b9.Thm_Han2026Stern_prop_psi
import Theorems.hex_e7.hex_44.Thm_Han2026Stern_coro_parity

open Han2026Stern

theorem solution (n : ℕ) (hn : 2 ≤ n) (h4 : n % 4 ≠ 1) :
    hankel stern n ≠ 0 ∧ padicValInt 2 (hankel stern n) = n - 2 := by
  have ho := (coro_parity (n - 2)).mpr (by omega)
  rw [Int.odd_iff] at ho
  have hnz : hankel psi (n - 2) ≠ 0 := by omega
  have hv : padicValInt 2 (hankel psi (n - 2)) = 0 := by
    apply padicValInt.eq_zero_of_not_dvd
    omega
  have hp : padicValInt 2 ((2 : ℤ) ^ (n - 2)) = n - 2 := by
    simp [padicValInt]
  have hs : padicValInt 2 ((-1 : ℤ) ^ (n - 1)) = 0 := by simp [padicValInt]
  rw [prop_psi n hn]
  have hsign : (-1 : ℤ) ^ (n - 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hpow : (2 : ℤ) ^ (n - 2) ≠ 0 := by positivity
  exact ⟨mul_ne_zero (mul_ne_zero hsign hpow) hnz, by
    rw [padicValInt.mul (mul_ne_zero hsign hpow) hnz, padicValInt.mul hsign hpow, hs, hp, hv]
    simp⟩
