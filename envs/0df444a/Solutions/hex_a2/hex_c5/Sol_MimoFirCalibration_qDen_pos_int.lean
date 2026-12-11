-- Prove2me | solution 1 for MimoFirCalibration.qDen_pos_int
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T20:54:59.675426+00:00
-- url     : https://prove2.me/submissions/ab545417-1540-4217-ab14-bc01d7639a05

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution (a : Q) : (0 : Int) < (a.den : Int) := by
  exact Int.ofNat_lt.mpr a.den_pos
