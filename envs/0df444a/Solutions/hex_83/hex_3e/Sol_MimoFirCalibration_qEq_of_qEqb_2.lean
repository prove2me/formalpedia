-- Prove2me | solution 2 for MimoFirCalibration.qEq_of_qEqb
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:56:27.105381+00:00
-- url     : https://prove2.me/submissions/7770c237-208d-4915-b519-811e9d767918

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution {a b : Q} (h : qEqb a b = true) : qEq a b := by
  unfold qEqb at h
  exact beq_iff_eq.mp h
