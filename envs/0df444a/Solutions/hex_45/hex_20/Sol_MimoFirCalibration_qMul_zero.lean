-- Prove2me | solution 1 for MimoFirCalibration.qMul_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:55:38.565695+00:00
-- url     : https://prove2.me/submissions/6534b3db-cbc7-42ac-a301-6c62448f948d

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution (a : Q) : qEq (qMul a qZero) qZero := by
  simp [qEq, qMul, qZero, qOfInt]
