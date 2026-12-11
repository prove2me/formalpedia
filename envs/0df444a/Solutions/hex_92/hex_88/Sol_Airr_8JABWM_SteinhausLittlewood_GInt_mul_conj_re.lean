-- Prove2me | solution 1 for Airr_8JABWM.SteinhausLittlewood.GInt.mul_conj_re
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:11:54.019532+00:00
-- url     : https://prove2.me/submissions/b0aa58f7-f824-42a1-9d50-ad7acb494ce1

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution (a : GInt) : (a * a.conj).re = a.normSq := by
  change a.re * a.re - a.im * (-a.im) = a.re * a.re + a.im * a.im
  have h : a.im * (-a.im) = -(a.im * a.im) := Int.mul_neg a.im a.im
  omega
