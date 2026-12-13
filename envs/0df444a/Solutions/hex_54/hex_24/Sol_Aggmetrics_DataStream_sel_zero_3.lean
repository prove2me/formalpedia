-- Prove2me | solution 3 for Aggmetrics.DataStream.sel_zero
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:24:24.741086+00:00
-- url     : https://prove2.me/submissions/2caf1079-a4a2-41e8-95bb-a8cb946e149e

import Mathlib
import Definitions.hex_4d.hex_e4.Def_Aggmetrics_Basic
import Definitions.hex_54.hex_8e.Def_Aggmetrics_DataStreamTemporal
set_option autoImplicit true
open Finset Matrix
open Aggmetrics Aggmetrics.DataStream
theorem solution {m : ℕ} (j l : Fin m) : sel j 0 l = if l = j then 1 else 0 := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold sel; first | rfl | simp_all | ring | omega | grind | aesop)
