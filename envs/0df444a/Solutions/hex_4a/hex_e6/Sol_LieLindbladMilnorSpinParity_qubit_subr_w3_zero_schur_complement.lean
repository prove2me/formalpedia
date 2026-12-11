-- Prove2me | solution 1 for LieLindbladMilnorSpinParity.qubit_subr_w3_zero_schur_complement
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T08:10:18.224591+00:00
-- url     : https://prove2.me/submissions/bc20a59c-5b85-41cb-bcb7-3c4903e92a6d

import Definitions.hex_95.hex_03.Def_LieLindbladMilnorSpinParity_83BB30

open LieLindbladMilnorSpinParity

theorem solution (w1 w2 k : Int) :
    let a11 := 2 * w1 * w1 + w1 * w2 - 2 * k * w1
    let a22 := 2 * w2 * w2 + w1 * w2 - 2 * k * w2
    let a33 := w1 * w2
    let a12 := w1 * w2
    let a13 := -w1 * w2
    let a23 := -w1 * w2
    (a33 * a11 - a13 * a13 = 2 * w1 * w1 * w2 * (w1 - k)) ∧
    (a33 * a22 - a23 * a23 = 2 * w1 * w2 * w2 * (w2 - k)) ∧
    (a33 * a12 - a13 * a23 = 0) := by
  refine ⟨by grind, by grind, by grind⟩
