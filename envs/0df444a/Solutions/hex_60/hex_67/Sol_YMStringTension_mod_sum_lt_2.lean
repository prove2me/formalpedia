-- Prove2me | solution 2 for YMStringTension.mod_sum_lt
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T14:51:00.578986+00:00
-- url     : https://prove2.me/submissions/4a4d0788-0899-4a0e-a97d-09671473039a

import Definitions.hex_31.hex_3c.Def_StringTensionCerts_903B6R

open YMStringTension

theorem solution (m x y : Nat) (hx : x < m) (hy : y < m) :
    (x + y) % m = if x + y < m then x + y else x + y - m := by
  by_cases h : x + y < m
  · simp [h, Nat.mod_eq_of_lt h]
  · simp only [h, ↓reduceIte]
    have hge : m <= x + y := by omega
    have hlt2 : x + y - m < m := by omega
    have heq : x + y = (x + y - m) + m := by omega
    have hstep : (x + y) % m = ((x + y - m) + m) % m := congrArg (fun z => z % m) heq
    rw [hstep, Nat.add_mod_right, Nat.mod_eq_of_lt hlt2]
