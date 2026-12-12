-- Prove2me | solution 1 for HardyCarlemanHilbertOpial.hilbert_cauchy_det_step_and_diag
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-12T11:52:28.199586+00:00
-- url     : https://prove2.me/submissions/85750b31-9372-4c63-8f57-7daa0ed16d16

import Mathlib
import Definitions.hex_68.hex_95.Def_HardyCarlemanHilbertOpial_96Q98H
open HardyCarlemanHilbertOpial

theorem solution :
    checkHilbertInvAndStepFrac 1 = true ∧
    checkHilbertInvAndStepFrac 2 = true ∧
    checkHilbertInvAndStepFrac 3 = true ∧
    checkHilbertInvAndStepFrac 4 = true ∧
    checkHilbertInvAndStepFrac 5 = true := by decide
