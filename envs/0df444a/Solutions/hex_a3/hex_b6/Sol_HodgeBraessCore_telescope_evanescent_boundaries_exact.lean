-- Prove2me | solution 1 for HodgeBraessCore.telescope_evanescent_boundaries_exact
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-10T23:57:25.578675+00:00
-- url     : https://prove2.me/submissions/6ab7763c-4dce-4483-a807-686d3a64059e

import Definitions.hex_3e.hex_58.Def_HodgeBraessCore_8YFBTZ

open HodgeBraessCore

theorem solution (q : Int) :
    2 * (q * q - 1) - q * q = q * q - 2 ∧
    q * q * q - q * (q * q - 1) = q ∧
    (q * q - 1) - (q * q - 2) = 1 := by
  refine ⟨by omega, ?_, by omega⟩
  rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc]
  omega
