-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.cs_bessel_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:12:22.584815+00:00
-- url     : https://prove2.me/submissions/934ed81e-48e6-4f53-90b5-6572912c915e

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution (a b : Int) :
    2 * (1 - a * b) = (1 - a * a) + (1 - b * b) + (a - b) * (a - b) := by
  have h1 : (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by
    have ha : (a - b) * (a - b) = a * (a - b) - b * (a - b) := Int.sub_mul a b (a - b)
    have hb : a * (a - b) = a * a - a * b := Int.mul_sub a a b
    have hc : b * (a - b) = b * a - b * b := Int.mul_sub b a b
    have hd : b * a = a * b := Int.mul_comm b a
    omega
  omega
