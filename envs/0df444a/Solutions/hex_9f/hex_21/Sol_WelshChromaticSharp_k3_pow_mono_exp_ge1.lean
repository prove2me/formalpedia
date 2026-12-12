-- Prove2me | solution 1 for WelshChromaticSharp.k3_pow_mono_exp_ge1
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T19:05:51.776116+00:00
-- url     : https://prove2.me/submissions/7077d990-5ce3-4563-b46b-b0aa41d2e0c7

import Definitions.hex_66.hex_96.Def_WelshChromaticSharp_9F4V5T

open WelshChromaticSharp

theorem solution {x : Nat} (hx : 1 ≤ x) {m n : Nat} (h : m ≤ n) :
    x ^ m ≤ x ^ n := by
  induction h with
  | refl => exact Nat.le_refl _
  | @step k _ ih =>
    calc x ^ m ≤ x ^ k := ih
      _ = x ^ k * 1 := (Nat.mul_one _).symm
      _ ≤ x ^ k * x := Nat.mul_le_mul_left _ hx
      _ = x ^ (k + 1) := (Nat.pow_succ x k).symm
