-- Prove2me | solution 1 for ConjectureCSharpExt.p_part_obstructions_general_dim
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:28:26.855278+00:00
-- url     : https://prove2.me/submissions/7feb01b6-e2d0-4712-ad1b-5abec0b1a4e9

import Definitions.hex_28.hex_b3.Def_ConjectureCSharpExt_94DRKF

open ConjectureCSharpExt

theorem solution (p d : Nat) (hp : 2 ≤ p) :
    (1 ≤ d → p ^ d < p ^ (2 * d)) ∧
    (2 ≤ d → p < p ^ d) := by
  refine ⟨?_, ?_⟩
  · intro hd
    have hpos : 0 < p ^ d := Nat.pow_pos (by omega)
    have hgt1 : 1 < p ^ d := by
      have h1 : p ^ 1 ≤ p ^ d := Nat.pow_le_pow_right (by omega) hd
      simp only [Nat.pow_one] at h1
      omega
    have hmul : p ^ d * 1 < p ^ d * p ^ d := Nat.mul_lt_mul_of_pos_left hgt1 hpos
    have hexp : p ^ d * p ^ d = p ^ (2 * d) := by
      rw [← Nat.pow_add]
      have : d + d = 2 * d := by omega
      rw [this]
    rw [Nat.mul_one, hexp] at hmul
    exact hmul
  · intro hd
    have h1 : p ^ 2 ≤ p ^ d := Nat.pow_le_pow_right (by omega) hd
    have h2 : p < p ^ 2 := by
      have hp1 : 1 < p := by omega
      have hmul : p * 1 < p * p := Nat.mul_lt_mul_of_pos_left hp1 (by omega)
      have hsq : p * p = p ^ 2 := by simp [Nat.pow_succ, Nat.pow_zero]
      rw [Nat.mul_one, hsq] at hmul
      exact hmul
    exact Nat.lt_of_lt_of_le h2 h1
