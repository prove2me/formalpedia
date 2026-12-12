-- Prove2me | solution 1 for WelshChromaticSharp.k3_pow_le_pow_left
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:05:35.033613+00:00
-- url     : https://prove2.me/submissions/4addc157-f0a8-43ce-b1a4-4622deebb75a

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem solution {x y : Nat} (h : x ≤ y) (n : Nat) : x ^ n ≤ y ^ n := by
  induction n with
  | zero => exact Nat.le_refl 1
  | succ n ih => exact Nat.mul_le_mul ih h
