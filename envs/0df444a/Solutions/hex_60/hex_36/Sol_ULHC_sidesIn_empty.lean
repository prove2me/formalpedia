-- Prove2me | solution 1 for ULHC.sidesIn_empty
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:42:53.755625+00:00
-- url     : https://prove2.me/submissions/b7e9ca64-4a82-4a9c-acaf-a8e0c32bcd7b

import Definitions.hex_df.hex_ae.Def_ULHC_L57
import Definitions.hex_50.hex_78.Def_ULHC_Dual
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset Classical
namespace ULHC
theorem _root_.solution (c : Pt) : sidesIn ∅ c = 0 := by
  simp [sidesIn, ind]
end ULHC
