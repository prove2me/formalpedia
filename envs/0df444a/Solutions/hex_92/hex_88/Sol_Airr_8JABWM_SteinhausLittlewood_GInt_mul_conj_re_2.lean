-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.GInt.mul_conj_re
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:12:04.524744+00:00
-- url     : https://prove2.me/submissions/1685907c-c076-4ef5-a5d7-04e54c545f63

import Mathlib
import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt
theorem solution (a : GInt) : (a * a.conj).re = a.normSq := by
  show a.re * a.re - a.im * (-a.im) = a.re * a.re + a.im * a.im
  ring
