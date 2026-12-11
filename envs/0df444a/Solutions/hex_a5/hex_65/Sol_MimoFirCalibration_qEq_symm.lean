-- Prove2me | solution 1 for MimoFirCalibration.qEq_symm
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:55:36.403466+00:00
-- url     : https://prove2.me/submissions/1bd77be1-7003-4c76-8aac-e77c06a5c6df

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution {a b : Q} (h : qEq a b) : qEq b a := by
  unfold qEq at *
  omega
