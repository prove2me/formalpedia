-- Prove2me | solution 2 for HardyCarlemanHilbertOpial.hilbert_cauchy_det_step_and_diag
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T12:54:48.542+00:00
-- url     : https://prove2.me/submissions/51e4bcda-8eb7-47d4-aa6c-a50893018371

import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H

open HardyCarlemanHilbertOpial

theorem solution :
    checkHilbertInvAndStepFrac 1 = true ∧
    checkHilbertInvAndStepFrac 2 = true ∧
    checkHilbertInvAndStepFrac 3 = true ∧
    checkHilbertInvAndStepFrac 4 = true ∧
    checkHilbertInvAndStepFrac 5 = true := by
  decide
