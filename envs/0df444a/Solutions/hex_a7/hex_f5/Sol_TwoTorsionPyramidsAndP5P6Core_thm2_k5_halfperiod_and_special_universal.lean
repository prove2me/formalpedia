-- Prove2me | solution 1 for TwoTorsionPyramidsAndP5P6Core.thm2_k5_halfperiod_and_special_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:56:07.840931+00:00
-- url     : https://prove2.me/submissions/017019d1-c360-4d6f-8ba8-8309e2c13534

import Definitions.hex_6e.hex_9b.Def_TwoTorsionPyramidsAndP5P6Core_8WSTV9

open TwoTorsionPyramidsAndP5P6Core

theorem solution (t : Nat) :
    let q := 8 * t + 3
    -- Half-period width-7 2-torsion pyramid at q + 1 = 8*t + 4 = 4*(2*t + 1), c = 1:
    (2 * lambdaPos q 1 0 = ((16 * t + 8 : Nat) : Int) ∧
     2 * lambdaPos q 1 1 = ((32 * t + 18 : Nat) : Int) ∧
     2 * lambdaPos q 1 2 = ((48 * t + 28 : Nat) : Int) ∧
     lambdaPos q 1 3 = ((32 * t + 19 : Nat) : Int) ∧
     2 * lambdaNeg q 1 1 = ((32 * t + 14 : Nat) : Int) ∧
     2 * lambdaNeg q 1 2 = ((48 * t + 20 : Nat) : Int) ∧
     lambdaNeg q 1 3 = ((32 * t + 13 : Nat) : Int)) ∧
    -- Exact 3x3 determinants for special residues r = 6 and r = 26:
    (2 * (2 * (-1 - 4 * (t : Int)) - 1) + (-1) * (0 - 2) = -((16 * t + 4 : Nat) : Int) ∧
     2 * (2 * (-3 - 4 * (t : Int)) + 1) + 1 * (0 - 2) = -((16 * t + 12 : Nat) : Int)) := by
  intro q
  unfold lambdaPos lambdaNeg
  refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩ <;> omega
