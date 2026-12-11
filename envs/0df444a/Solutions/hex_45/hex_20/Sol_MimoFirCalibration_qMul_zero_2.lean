-- Prove2me | solution 2 for MimoFirCalibration.qMul_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:58:31.810533+00:00
-- url     : https://prove2.me/submissions/cbc51202-d0b8-4164-a484-ab1d437e4e95

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution (a : Q) : qEq (qMul a qZero) qZero := by
  unfold qEq qMul qZero qOfInt
  simp
