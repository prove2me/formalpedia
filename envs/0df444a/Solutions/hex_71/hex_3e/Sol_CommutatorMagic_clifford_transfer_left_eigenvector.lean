-- Prove2me | solution 1 for CommutatorMagic.clifford_transfer_left_eigenvector
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T10:38:17.860018+00:00
-- url     : https://prove2.me/submissions/6b7bc24f-ddce-49b0-9770-4d9cedb8bf1c

import Definitions.hex_cc.hex_06.Def_CommutatorMagic_9R4V2A

open CommutatorMagic

theorem solution (a b x y : Int) :
    (a * x + (4 * b) * y) - 2 * (b * x + a * y) = (a - 2 * b) * (x - 2 * y) := by
  rw [Int.sub_mul, Int.mul_sub, Int.mul_sub, Int.mul_add]
  have h1 : (4 * b) * y = 4 * (b * y) := by ac_rfl
  have h2 : 2 * (a * y) = a * (2 * y) := by ac_rfl
  have h3 : (2 * b) * (2 * y) = 4 * (b * y) := by
    have h4 : (2 : Int) * 2 = 4 := rfl
    rw [← h4]; ac_rfl
  have h5 : 2 * (b * x) = (2 * b) * x := by ac_rfl
  rw [h1, h2, h3, h5]; omega
