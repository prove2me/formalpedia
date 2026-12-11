-- Prove2me | solution 2 for MimoFirCalibration.qEq_symm
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:57:23.620262+00:00
-- url     : https://prove2.me/submissions/4adc0aa0-9ef9-4311-957e-f473d40e6009

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution {a b : Q} (h : qEq a b) : qEq b a := h.symm
