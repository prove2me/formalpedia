-- Prove2me | solution 1 for TwoTorsionPyramidsAndP5P6Core.thm3_k6_special_and_sporadic_universal
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T03:56:24.534119+00:00
-- url     : https://prove2.me/submissions/aebe69f4-47f0-4027-afc6-f481612c42d8

import Definitions.hex_6e.hex_9b.Def_TwoTorsionPyramidsAndP5P6Core_8WSTV9

open TwoTorsionPyramidsAndP5P6Core

theorem solution (t : Nat) :
    -- r = 10: exact 2x2 determinant det([[-1, -2], [t, -1]]) = 2*t + 1
    ((-1 : Int) * (-1 : Int) - (-2 : Int) * (t : Int) = ((2 * t + 1 : Nat) : Int)) ∧
    -- r = 5 and r = 15: exact divisibility of the two non-unit invariant factors
    ((3 * t + 1) ∣ (15 * t + 5) ∧ (3 * t + 2) ∣ (15 * t + 10)) ∧
    -- r = 12: sporadic nullity 5*t^2 + 3*t = 0 <-> t = 0
    (5 * t * t + 3 * t = 0 ↔ t = 0) := by
  refine ⟨by omega, ⟨⟨5, by omega⟩, ⟨5, by omega⟩⟩, ?_⟩
  constructor
  · intro h
    cases t with
    | zero => rfl
    | succ n =>
      have hpos : 0 < 5 * (n + 1) * (n + 1) + 3 * (n + 1) := by omega
      omega
  · intro ht
    subst ht
    rfl
