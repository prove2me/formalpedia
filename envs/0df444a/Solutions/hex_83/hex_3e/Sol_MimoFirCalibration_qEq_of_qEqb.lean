-- Prove2me | solution 1 for MimoFirCalibration.qEq_of_qEqb
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:55:00.703607+00:00
-- url     : https://prove2.me/submissions/598905d8-bf5a-48e7-9dca-207f8d8f46ee

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution {a b : Q} (h : qEqb a b = true) : qEq a b := by
  unfold qEqb at h
  unfold qEq
  simpa using h
