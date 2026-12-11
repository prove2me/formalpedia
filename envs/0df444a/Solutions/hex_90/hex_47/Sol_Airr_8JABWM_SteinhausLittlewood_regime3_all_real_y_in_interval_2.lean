-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.regime3_all_real_y_in_interval
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:13:07.718475+00:00
-- url     : https://prove2.me/submissions/c00352ff-2d34-48df-be69-04a400b5825d

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution :
    checkRegime3Grid 100 8246 10000 = true := by
  decide
