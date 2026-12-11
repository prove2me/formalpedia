-- Prove2me | solution 1 for QuantumMorphogenesis.T36_strict_morphogenesis_growth_hierarchy
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T08:25:36.503146+00:00
-- url     : https://prove2.me/submissions/a6e461eb-6123-456f-abcc-f47d70759dee

import Mathlib.Tactic.NormNum

theorem solution :
    (-70 : Int) < 0 ∧ (0 : Int) < 133 ∧ (133 : Int) < 190 := by norm_num
