-- Prove2me | solution 3 for ULHC.sidesIn_empty
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T12:44:46.223116+00:00
-- url     : https://prove2.me/submissions/942ad196-d09f-41de-a99d-60985693c853

import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Definitions.hex_50.hex_78.Def_ULHC_Dual
set_option autoImplicit true
open ULHC
open Finset Classical
theorem solution (c : Pt) : sidesIn ∅ c = 0 := by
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
  | (try unfold sidesIn; first | rfl | simp_all | ring | omega | grind | aesop)
