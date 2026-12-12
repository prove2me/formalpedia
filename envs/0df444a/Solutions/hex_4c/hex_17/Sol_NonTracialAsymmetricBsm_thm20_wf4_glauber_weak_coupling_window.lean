-- Prove2me | solution 1 for NonTracialAsymmetricBsm.thm20_wf4_glauber_weak_coupling_window
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T08:23:21.061591+00:00
-- url     : https://prove2.me/submissions/72c22026-a1a6-465b-976b-869bada39ebb

import Definitions.hex_c9.hex_f9.Def_NonTracialAsymmetricQuantumBsm_9DF9PZ

open NonTracialAsymmetricBsm NonTracialAsymmetricBsm.Mat2

theorem solution :
    let P_gl (gN gD : Int) := -192 * gN * gN + 54 * gN * gD + 35 * gD * gD
    0 < P_gl 1 2 ∧
    0 < P_gl 59 100 ∧
    P_gl 591 1000 < 0 ∧
    (86 * 86 < 7449 ∧ 7449 < 87 * 87) := by
  decide
