-- Prove2me | solution 1 for NonlinearChoiAndo.pauli3_tr_x2_not_3_positive
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-07T18:20:13.159395+00:00
-- url     : https://prove2.me/submissions/f93124f3-e805-47cc-b3a1-0b6eebdaf31b

import Definitions.hex_cb.hex_03.Def_NonlinearChoiAndo

open NonlinearChoiAndo in
theorem solution :
    let b11 := pauliPairTrSq pI pI
    let b12 := pauliPairTrSq pI pJ
    let b13 := pauliPairTrSq pI pZ
    let b22 := pauliPairTrSq pJ pJ
    let b23 := pauliPairTrSq pJ pZ
    let b33 := pauliPairTrSq pZ pZ
    b11 = 2 ∧ b12 = -2 ∧ b13 = 2 ∧ b22 = 2 ∧ b23 = 2 ∧ b33 = 2 ∧
    b11 + b22 + b33 + 2 * b12 - 2 * b13 - 2 * b23 = -6 ∧
    b11 + b12 - b13 = -2 ∧
    b12 + b22 - b23 = -2 ∧
    b13 + b23 - b33 = 2 ∧
    b11 * (b22 * b33 - b23 * b23) - b12 * (b12 * b33 - b23 * b13) + b13 * (b12 * b23 - b22 * b13) = -32 := by
  decide
