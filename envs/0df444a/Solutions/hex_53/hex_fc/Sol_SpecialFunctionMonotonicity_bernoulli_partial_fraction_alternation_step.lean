-- Prove2me | solution 1 for SpecialFunctionMonotonicity.bernoulli_partial_fraction_alternation_step
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T21:59:50.346894+00:00
-- url     : https://prove2.me/submissions/2e6940f6-376b-4196-b616-f4ae2c3b06dd

import Mathlib
import Definitions.hex_b0.hex_4f.Def_SpecialFunctionMonotonicity_9W4B2K
open SpecialFunctionMonotonicity

theorem solution (t2 A : Int) :
    ∀ M : Nat, (t2 + A) * altGeomPoly t2 A M + (-1) ^ M * t2 ^ M = A ^ M := by
  intro M
  induction M with
  | zero => simp [altGeomPoly]
  | succ n ih =>
    simp only [altGeomPoly]
    have : (t2 + A) * (altGeomPoly t2 A n * A + (-1) ^ n * t2 ^ n) + (-1) ^ (n+1) * t2 ^ (n+1)
        = A * ((t2 + A) * altGeomPoly t2 A n + (-1) ^ n * t2 ^ n) := by ring
    rw [this, ih]; ring
