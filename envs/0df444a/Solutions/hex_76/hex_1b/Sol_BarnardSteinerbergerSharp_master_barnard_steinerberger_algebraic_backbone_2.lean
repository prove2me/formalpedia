-- Prove2me | solution 2 for BarnardSteinerbergerSharp.master_barnard_steinerberger_algebraic_backbone
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T10:54:54.821117+00:00
-- url     : https://prove2.me/submissions/7ea6c074-a66b-4c31-bfc4-40a6fdc137b7

import Mathlib.Tactic.NormNum
theorem solution :
    (16 : Int) * 10240 < 6627 * 25 ∧
    (25 : Int) * 6 < 5 * 32 ∧
    (1 : Int) * 25 < 16 * 2 ∧
    (8055898520 : Int) * 100 < 87 * 10000000000 ∧
    (1 : Int) * 10000 < 2 * 5471 := by norm_num
