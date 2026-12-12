-- Prove2me | solution 2 for CoolingCodesOptimalBounds.T10_family_B_property_A_and_open_gap_membership
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T23:45:57.875547+00:00
-- url     : https://prove2.me/submissions/65bd4353-9e41-4155-87f8-ee42d2fd444e

import Definitions.hex_fe.hex_ce.Def_CoolingCodesCert_8QF96M

open CoolingCodesOptimalBounds

theorem solution (w ell : Nat) (hw : 8 ≤ w) (hl : 1 ≤ ell) :
    (2 * w - 1) - (w - 1) = w ∧
    ell * w > ell * w - 1 ∧
    w - 3 ≤ w - 1 ∧
    w - 1 < (w - 3) * ((w - 2) / 3) - 1 := by
  have hdiv : 2 ≤ (w - 2) / 3 := by omega
  have hmul : (w - 3) * 2 ≤ (w - 3) * ((w - 2) / 3) := Nat.mul_le_mul_left (w - 3) hdiv
  refine ⟨by omega, ?_, by omega, by omega⟩
  have : 1 * 8 ≤ ell * w := Nat.mul_le_mul hl hw
  omega
