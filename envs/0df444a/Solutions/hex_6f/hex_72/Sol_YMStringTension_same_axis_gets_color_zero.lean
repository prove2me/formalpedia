-- Prove2me | solution 1 for YMStringTension.same_axis_gets_color_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:50:13.0111+00:00
-- url     : https://prove2.me/submissions/05929978-dc74-4540-ad3b-9603a643027c

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (d mu : Nat) (hd : d >= 2) (hmu : mu < d) :
    rrColor d (nodeToLabel d mu 0) (nodeToLabel d mu 1) = 0 := by
  unfold rrColor nodeToLabel
  by_cases h : mu = d - 1
  · simp [h]
    omega
  · simp [h]
    have e : mu + 1 + (2 * d - 1 - (mu + 1)) = 2 * d - 1 := by omega
    rw [if_neg (by omega), if_neg (by omega), e]
    exact Nat.mul_mod_left d (2 * d - 1)
