-- Prove2me | solution 1 for Helfgott.ramare_moebius_gap
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-12T06:03:12.837208+00:00
-- url     : https://prove2.me/submissions/29b7f419-8af3-4165-8231-0de01de9cfba
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib

import Theorems.hex_eb.hex_e4.Thm_Helfgott_ramare_moebius_cert_gap

open Finset
open scoped ArithmeticFunction.Moebius

theorem solution (x : ℝ) (hx : 11815 ≤ x) :
    |∑ n ∈ Icc 1 ⌊x⌋₊, (ArithmeticFunction.moebius n : ℝ) / n| ≤ 0.03 / Real.log x := by
  exact Helfgott.ramare_moebius_cert_gap x hx
