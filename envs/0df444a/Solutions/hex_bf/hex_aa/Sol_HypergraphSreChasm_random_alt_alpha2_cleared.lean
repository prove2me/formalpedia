-- Prove2me | solution 1 for HypergraphSreChasm.random_alt_alpha2_cleared
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T17:53:21.448949+00:00
-- url     : https://prove2.me/submissions/391fa585-d478-4ab8-bf07-afd2d41f205a

import Definitions.hex_6b.hex_cd.Def_HypergraphSreChasm_8HBTXD

open HypergraphSreChasm

theorem solution (n : Nat) (hn : 2 ≤ n) :
    4 ^ n + 4 * (2 ^ n - 1) * (3 * 2 ^ (n - 1) - 2)
      = 7 * 4 ^ n - 14 * 2 ^ n + 8 := by
  have h1 : 2 * 2 ^ (n - 1) = 2 ^ n := by
    have hsub : n = (n - 1) + 1 := by omega
    have hpow : 2 ^ n = 2 ^ (n - 1) * 2 := by
      calc 2 ^ n = 2 ^ ((n - 1) + 1) := by rw [← hsub]
        _ = 2 ^ (n - 1) * 2 := Nat.pow_succ 2 (n - 1)
    omega
  have h2 : 4 ^ n = 2 ^ n * 2 ^ n := by
    have : 4 = 2 * 2 := by decide
    rw [this, Nat.mul_pow]
  have h4 : 2 ≤ 2 ^ (n - 1) := by
    have : 1 ≤ n - 1 := by omega
    calc 2 = 2 ^ 1 := by decide
      _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by omega) this
  have h5 : 4 ≤ 2 ^ n := by omega
  have h6 : 4 * (3 * 2 ^ (n - 1) - 2) = 6 * 2 ^ n - 8 := by omega
  have h7 : 4 * (2 ^ n - 1) * (3 * 2 ^ (n - 1) - 2) = (2 ^ n - 1) * (6 * 2 ^ n - 8) := by
    rw [Nat.mul_comm 4 (2 ^ n - 1), Nat.mul_assoc, h6]
  rw [h7, h2]
  obtain ⟨k, hk⟩ : ∃ k, 2 ^ n = k + 4 := ⟨2 ^ n - 4, by omega⟩
  rw [hk]
  have hsub1 : k + 4 - 1 = k + 3 := by omega
  have hsub2 : 6 * (k + 4) - 8 = 6 * k + 16 := by omega
  rw [hsub1, hsub2]
  have hexpL : (k + 4) * (k + 4) + (k + 3) * (6 * k + 16) = 7 * k * k + 42 * k + 64 := by grind
  have hexpR : 7 * ((k + 4) * (k + 4)) = 7 * k * k + 56 * k + 112 := by grind
  rw [hexpL, hexpR]
  omega
