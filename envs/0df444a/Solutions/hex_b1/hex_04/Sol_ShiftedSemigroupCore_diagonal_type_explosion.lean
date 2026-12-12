-- Prove2me | solution 1 for ShiftedSemigroupCore.diagonal_type_explosion
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:05:30.743353+00:00
-- url     : https://prove2.me/submissions/9635617c-9e03-40ff-b0ef-ccae90a8d373

import Definitions.hex_be.hex_69.Def_ShiftedSemigroupCore_9RP8T2
import Theorems.hex_c2.hex_b3.Thm_ShiftedSemigroupCore_geomSpan_identity
import Theorems.hex_42.hex_ad.Thm_ShiftedSemigroupCore_succ_pow_ge_bernoulli

open ShiftedSemigroupCore

theorem solution (d : Nat) (hd : 2 ≤ d) :
    2 * (d - 1) ^ d < d ^ d ∧
    (d - 1) * geomSpan d d < 2 * (d ^ d - (d - 1) ^ d) := by
  have hbern := succ_pow_ge_bernoulli (d - 1) d (by omega)
  have hd1 : d - 1 + 1 = d := by omega
  rw [hd1] at hbern
  have hsplit : d * (d - 1) ^ (d - 1) = (d - 1) ^ d + (d - 1) ^ (d - 1) := by
    have h1 := Nat.add_mul (d - 1) 1 ((d - 1) ^ (d - 1))
    rw [hd1, Nat.one_mul] at h1
    have h2 : (d - 1) * (d - 1) ^ (d - 1) = (d - 1) ^ d := by
      rw [Nat.mul_comm]
      have h3 : (d - 1) ^ (d - 1) * (d - 1) = (d - 1) ^ (d - 1 + 1) := rfl
      rw [h3, hd1]
    rw [h2] at h1
    exact h1
  have hpos : 1 ≤ (d - 1) ^ (d - 1) := Nat.pow_pos (by omega)
  have hlt : 2 * (d - 1) ^ d < d ^ d := by omega
  have hid : (d - 1) * geomSpan d d + 1 = d ^ d := geomSpan_identity d (by omega) d
  exact ⟨hlt, by omega⟩
