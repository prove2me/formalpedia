-- Prove2me | solution 2 for Airr_8JABWM.SteinhausLittlewood.GInt.mul_conj_im
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-11T02:12:10.700876+00:00
-- url     : https://prove2.me/submissions/409704b1-20c5-4052-8a21-1cd725c63913

import Definitions.hex_6d.hex_56.Def_SteinhausLittlewood_8JABWM

open Airr_8JABWM.SteinhausLittlewood Airr_8JABWM.SteinhausLittlewood.GInt Airr_8JABWM SteinhausLittlewood GInt

theorem solution (a : GInt) : (a * a.conj).im = 0 := by
  change a.re * (-a.im) + a.im * a.re = 0
  have h : a.re * (-a.im) = -(a.re * a.im) := Int.mul_neg a.re a.im
  have hc : a.im * a.re = a.re * a.im := Int.mul_comm a.im a.re
  omega
