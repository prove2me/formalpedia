-- Prove2me | solution 1 for MimoFirCalibration.qAdd_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:55:39.435851+00:00
-- url     : https://prove2.me/submissions/ad64ad72-137f-4ec8-a34c-e650bff378f7

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution (a : Q) : qEq (qAdd a qZero) a := by
  simp [qEq, qAdd, qZero, qOfInt]
