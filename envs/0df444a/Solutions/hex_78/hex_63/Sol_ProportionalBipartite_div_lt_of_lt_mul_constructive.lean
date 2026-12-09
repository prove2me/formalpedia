-- Prove2me | solution 1 for ProportionalBipartite.div_lt_of_lt_mul_constructive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T14:41:19.079653+00:00
-- url     : https://prove2.me/submissions/7e4e1353-ab37-4cab-a7fb-7e77df41145c

import Definitions.hex_5c.hex_27.Def_ProportionalBipartiteCore_96180M

open ProportionalBipartite ProportionalBipartite.PinchParams PinchParams

theorem solution {a b k : Nat} (h : a < k * b) :
    a / k < b := by
  by_cases hge : b ≤ a / k
  · have hmul : k * b ≤ k * (a / k) := Nat.mul_le_mul_left k hge
    have hle : k * (a / k) ≤ a := Nat.mul_div_le a k
    omega
  · omega
