-- Prove2me | solution 3 for Aggmetrics.DataStream.sel_one
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T09:40:49.538835+00:00
-- url     : https://prove2.me/submissions/d22c328a-858d-43d0-9a00-0e555404b062

import Definitions.hex_4d.hex_e4.Def_Aggmetrics_Basic
import Definitions.hex_54.hex_8e.Def_Aggmetrics_DataStreamTemporal
set_option autoImplicit true
open Finset Matrix
open Aggmetrics Aggmetrics.DataStream
theorem solution {m : ℕ} (j l : Fin m) : sel j 1 l = if l = j then 0 else 1 := by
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
