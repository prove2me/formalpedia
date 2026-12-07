-- Prove2me | solution 1 for NonlinearChoiAndo.x2_not_2_positive_exact_witness
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:19:47.883001+00:00
-- url     : https://prove2.me/submissions/9dd1632d-e88b-417b-8940-4306e34c2dfb

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution :
    let V1 : Mat2 := ⟨1, 0, 0, 3⟩
    let V2 : Mat2 := ⟨0, 1, 3, 0⟩
    let A := Mat2.mul V1 V1.trans
    let B := Mat2.mul V1 V2.trans
    let C := Mat2.mul V2 V2.trans
    let A2 := Mat2.sq A
    let B2 := Mat2.sq B
    let C2 := Mat2.sq C
    A = ⟨1, 0, 0, 9⟩ ∧ B = ⟨0, 3, 3, 0⟩ ∧ C = ⟨1, 0, 0, 9⟩ ∧
    A2.a + C2.a - 2 * B2.a = -16 ∧
    A2.a + C2.a - 2 * B2.a < 0 := by
  decide
