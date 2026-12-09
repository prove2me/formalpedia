-- Prove2me | solution 1 for FrontierF131.homogeneous_hamming_formula_samples
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-08T22:48:05.189421+00:00
-- url     : https://prove2.me/submissions/98d99827-9f4c-42d7-ae3c-61ed3323daac

theorem solution :
    let d3q5 := 3 * 4 * 5 * 5
    let snf35 := 1 * 1 * 5 * (3 * 5 * 4)
    let d4q3 := 4 * 2 * 3 * 3 * 3
    let snf43 := 1 * 1 * 3 * 3 * (4 * 3 * 2)
    d3q5 = 300 ∧ snf35 = 300 ∧ d4q3 = 216 ∧ snf43 = 216 := by
  decide
