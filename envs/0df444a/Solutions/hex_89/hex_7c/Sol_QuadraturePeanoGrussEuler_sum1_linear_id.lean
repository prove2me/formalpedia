-- Prove2me | solution 1 for QuadraturePeanoGrussEuler.sum1_linear_id
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T17:24:59.20946+00:00
-- url     : https://prove2.me/submissions/73390479-3c8e-4211-8be4-0006654ccb47

import Definitions.hex_68.hex_b1.Def_QuadraturePeanoGrussEuler_9Z99G8

open QuadraturePeanoGrussEuler

theorem solution :
    ∀ m : Nat, 2 * sum1 (fun j => (j : Int)) m = (m : Int) * ((m : Int) + 1)
  | 0 => by simp [sum1]
  | m + 1 => by
    have ih := solution m
    rw [sum1]
    have hcast : (((m + 1 : Nat) : Int)) = (m : Int) + 1 := by omega
    rw [hcast]
    grind
