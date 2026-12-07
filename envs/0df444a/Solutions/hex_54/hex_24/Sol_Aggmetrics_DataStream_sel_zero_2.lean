-- Prove2me | solution 2 for Aggmetrics.DataStream.sel_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:44:41.076862+00:00
-- url     : https://prove2.me/submissions/57a34bdf-0e84-482b-9fb1-4d0b2fb09f19

import Definitions.hex_4d.hex_e4.Def_Aggmetrics_Basic
import Definitions.hex_54.hex_8e.Def_Aggmetrics_DataStreamTemporal
set_option autoImplicit true
open Finset Matrix
open Aggmetrics Aggmetrics.DataStream
theorem solution {m : ℕ} (j l : Fin m) : sel j 0 l = if l = j then 1 else 0 := by 
  first | rfl | exact map_zero _ | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | ring | omega
