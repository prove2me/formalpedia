-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.cs_bessel_identity
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-11T02:13:13.161898+00:00
-- url     : https://prove2.me/submissions/8f6b7796-ee83-494c-b571-fda30d768cfb

import Mathlib
import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt
theorem solution (a b : Int) :
    2 * (1 - a * b) = (1 - a * a) + (1 - b * b) + (a - b) * (a - b) := by ring
