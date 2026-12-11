-- Prove2me | solution 1 for ConantFreitagMubayiTerry2026.pow3_sum_lt
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:08:06.414424+00:00
-- url     : https://prove2.me/submissions/6cd8d255-3ecc-4751-8d3b-5b834429886b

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

end ConantFreitagMubayiTerry2026

open ConantFreitagMubayiTerry2026
open scoped BigOperators

theorem solution {a b n : ℕ} (hab : a ≤ b) (hbn : b < n) : 3 ^ a + 3 ^ b < 3 ^ n :=
  pow3_sum_lt' hab hbn
