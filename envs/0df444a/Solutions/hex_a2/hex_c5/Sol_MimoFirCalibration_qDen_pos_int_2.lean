-- Prove2me | solution 2 for MimoFirCalibration.qDen_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:56:38.404203+00:00
-- url     : https://prove2.me/submissions/e48d52b7-be2e-4f8f-a123-286e8dead36a

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution (a : Q) : (0 : Int) < (a.den : Int) := by
  have := a.den_pos; omega
