-- Prove2me | solution 2 for MimoFirCalibration.qAdd_zero
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T20:58:20.30809+00:00
-- url     : https://prove2.me/submissions/1c0bffca-7e46-42bf-b317-49b6285c26c5

import Definitions.hex_8e.hex_49.Def_MimoFirCalibration_82XVWG

open MimoFirCalibration

theorem solution (a : Q) : qEq (qAdd a qZero) a := by
  unfold qEq qAdd qZero qOfInt
  simp
