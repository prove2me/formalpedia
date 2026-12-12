-- Prove2me | solution 2 for SpecialFunctionMonotonicity.bernoulli_partial_fraction_alternation_step
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T22:50:50.470321+00:00
-- url     : https://prove2.me/submissions/f76db7e7-1d63-493c-ad3f-4f54fcc8d40c

import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K

open SpecialFunctionMonotonicity

theorem solution (t2 A : Int) :
    ∀ M : Nat, (t2 + A) * altGeomPoly t2 A M + (-1) ^ M * t2 ^ M = A ^ M
  | 0 => by simp [altGeomPoly]
  | M + 1 => by
    have ih := solution t2 A M
    simp only [altGeomPoly]
    have hp1 : (-1 : Int) ^ (M + 1) = -((-1 : Int) ^ M) := by grind
    have hp2 : t2 ^ (M + 1) = t2 ^ M * t2 := by grind
    have hp3 : A ^ (M + 1) = A ^ M * A := by grind
    rw [hp1, hp2, hp3]
    grind
