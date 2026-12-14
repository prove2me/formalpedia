-- Prove2me | solution 3 for ULHC.T.fuelN_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T03:17:13.603467+00:00
-- url     : https://prove2.me/submissions/a1c9fc93-aeab-4a2d-9855-fa61c7351da3

import Mathlib
import Definitions.hex_d8.hex_b3.Def_ULHC_Timed_Strips
import Definitions.hex_90.hex_19.Def_ULHC_Timed_MinPath
import Definitions.hex_17.hex_8a.Def_ULHC_Timed_TwoFactor
import Definitions.hex_95.hex_40.Def_ULHC_CostAlg
import Definitions.hex_fe.hex_26.Def_ULHC_Timed_Alg
set_option autoImplicit true
open ULHC ULHC.T
open Finset
theorem solution (V : Finset Pt) : fuelN V.card = fuel V := by
  try intros
  first
  | rfl
  | omega
  | ring
  | norm_num
  | decide
  | simp
  | simp_all
  | (norm_cast; first | omega | ring | simp_all)
  | (simp_all; first | omega | ring | norm_num)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold fuelN; try unfold V.card; try unfold fuel; first | rfl | omega | ring | norm_num | simp_all | grind)
