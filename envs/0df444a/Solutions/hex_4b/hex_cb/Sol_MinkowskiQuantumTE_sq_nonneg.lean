-- Prove2me | solution 1 for MinkowskiQuantumTE.sq_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T18:25:54.41591+00:00
-- url     : https://prove2.me/submissions/a7e06169-0056-4b67-9ea1-89c58f6e3115

import Definitions.hex_d6.hex_37.Def_MinkowskiQuantumTangElphickCore_8X3BT0

open MinkowskiQuantumTE MinkowskiQuantumTE.ZQ MinkowskiQuantumTE.ZG

theorem solution (a : Int) : 0 ≤ a * a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have h' : 0 ≤ -a := by omega
    have eq : a * a = (-a) * (-a) := (Int.neg_mul_neg a a).symm
    rw [eq]
    exact Int.mul_nonneg h' h'
