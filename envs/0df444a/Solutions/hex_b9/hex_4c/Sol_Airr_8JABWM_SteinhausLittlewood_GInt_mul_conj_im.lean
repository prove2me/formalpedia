-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.GInt.mul_conj_im
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:11:32.294898+00:00
-- url     : https://prove2.me/submissions/e399d581-af1e-49f8-9236-514a9527ff4f

import Mathlib
import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt
theorem solution (a : GInt) : (a * a.conj).im = 0 := by
  show a.re * (-a.im) + a.im * a.re = 0
  ring
