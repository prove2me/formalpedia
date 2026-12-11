-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.pow3_sum_injective
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:08:07.134931+00:00
-- url     : https://prove2.me/submissions/f59def91-6052-4946-bb7c-693f8aecd472

import Definitions.hex_30.hex_5e.Def_ConantFreitagMubayiTerry2026_Defs
import Mathlib

namespace ConantFreitagMubayiTerry2026

open scoped BigOperators

theorem pow3_sum_lt' {a b n : ℕ} (hab : a ≤ b) (hbn : b < n) : 3 ^ a + 3 ^ b < 3 ^ n := by
  have h1 : 3 ^ a ≤ 3 ^ b := Nat.pow_le_pow_right (by norm_num) hab
  have h2 : 3 ^ (b + 1) ≤ 3 ^ n := Nat.pow_le_pow_right (by norm_num) hbn
  have h3 : 3 ^ (b + 1) = 3 * 3 ^ b := by ring
  have h4 : 0 < 3 ^ b := by positivity
  omega

theorem pow3_sum_injective' {a b a' b' : ℕ} (hab : a ≤ b) (hab' : a' ≤ b')
    (h : 3 ^ a + 3 ^ b = 3 ^ a' + 3 ^ b') : a = a' ∧ b = b' := by
  have key : ∀ {a b a' b' : ℕ}, a ≤ b → a' ≤ b' → 3 ^ a + 3 ^ b = 3 ^ a' + 3 ^ b' → ¬ b < b' := by
    intro a b a' b' hab hab' h hlt
    have h1 := pow3_sum_lt' hab hlt
    have h2 : 0 < 3 ^ a' := by positivity
    omega
  have hb : b = b' := by
    have h1 := key hab hab' h
    have h2 := key hab' hab h.symm
    omega
  subst hb
  have ha : 3 ^ a = 3 ^ a' := by omega
  exact ⟨Nat.pow_right_injective (by norm_num : 2 ≤ 3) ha, rfl⟩

end ConantFreitagMubayiTerry2026

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution {a b a' b' : ℕ} (hab : a ≤ b) (hab' : a' ≤ b')
    (h : 3 ^ a + 3 ^ b = 3 ^ a' + 3 ^ b') : a = a' ∧ b = b' :=
  pow3_sum_injective' hab hab' h
