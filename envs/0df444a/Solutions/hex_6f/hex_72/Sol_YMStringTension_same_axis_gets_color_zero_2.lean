-- Prove2me | solution 2 for YMStringTension.same_axis_gets_color_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:51:29.262991+00:00
-- url     : https://prove2.me/submissions/db870af7-b4e2-4f9e-939a-920c0060729d

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (d mu : Nat) (hd : d >= 2) (hmu : mu < d) :
    rrColor d (nodeToLabel d mu 0) (nodeToLabel d mu 1) = 0 := by
  unfold rrColor nodeToLabel
  by_cases hlast : mu = d - 1
  · have hmne : 0 ≠ 2 * d - 1 := by omega
    simp [hlast, hmne]
  · have hne1 : mu + 1 ≠ 2 * d - 1 := by omega
    have hne2 : 2 * d - 1 - (mu + 1) ≠ 2 * d - 1 := by omega
    have hsum : mu + 1 + (2 * d - 1 - (mu + 1)) = 2 * d - 1 := by omega
    simp [hlast, hne1, hne2, hsum]
