-- Prove2me | solution 1 for YMPolyakovPhase.ridge_double_counting
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T00:04:01.057329+00:00
-- url     : https://prove2.me/submissions/f040f163-3606-4329-9ba1-e0e9009f0170

import Definitions.hex_0e.hex_4e.Def_PolyakovPhaseCerts_8RE990

open YMPolyakovPhase

theorem solution (D R area : Nat) (h : 2 * R <= 2 * (D - 1) * area) :
    R <= (D - 1) * area := by
  rw [Nat.mul_assoc] at h
  omega
