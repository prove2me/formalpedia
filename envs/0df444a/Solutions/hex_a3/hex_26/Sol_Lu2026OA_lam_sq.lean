-- Prove2me | solution 1 for Lu2026OA.lam_sq
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T00:41:29.345588+00:00
-- url     : https://prove2.me/submissions/8739e1b8-a113-45fa-b20b-83830f2e8778

import Definitions.hex_75.hex_d3.Def_Lu2026OA_Defs
import Mathlib
open Lu2026OA

theorem solution (s : ℕ) (hs : 5 ≤ s) (hcop : Nat.Coprime s 6) : lam s * lam s = 1 := by
  have h6 : s % 6 = 1 ∨ s % 6 = 5 := by
    have h2 : ¬ 2 ∣ s := fun h => absurd (Nat.Coprime.coprime_dvd_left h hcop) (by decide)
    have h3 : ¬ 3 ∣ s := fun h => absurd (Nat.Coprime.coprime_dvd_left h hcop) (by decide)
    omega
  unfold lam
  rcases h6 with h | h
  · rw [if_pos h]
    have hz : ((s * (s + 2) : ℕ) : ZMod (3 * s)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      obtain ⟨c, hc⟩ : 3 ∣ s + 2 := by omega
      exact ⟨c, by rw [hc]; ring⟩
    push_cast at hz
    linear_combination hz
  · rw [if_neg (by omega)]
    have hz : ((s * (s - 2) : ℕ) : ZMod (3 * s)) = 0 := by
      rw [ZMod.natCast_eq_zero_iff]
      obtain ⟨c, hc⟩ : 3 ∣ s - 2 := by omega
      exact ⟨c, by rw [hc]; ring⟩
    rw [Nat.cast_mul, Nat.cast_sub (by omega)] at hz
    push_cast at hz
    linear_combination hz


