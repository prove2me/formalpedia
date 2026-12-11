-- Prove2me | solution 1 for YMStringTension.mod_sum_lt
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T14:49:42.464606+00:00
-- url     : https://prove2.me/submissions/d13568bd-a39a-429a-bd3c-34fabb6b89db

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (m x y : Nat) (hx : x < m) (hy : y < m) :
    (x + y) % m = if x + y < m then x + y else x + y - m := by
  by_cases h : x + y < m
  · rw [if_pos h]; exact Nat.mod_eq_of_lt h
  · rw [if_neg h, Nat.mod_eq_sub_mod (by omega)]
    exact Nat.mod_eq_of_lt (by omega)
