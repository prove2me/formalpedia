-- Prove2me | solution 1 for ULHC.par_sub_sub
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:00:06.446507+00:00
-- url     : https://prove2.me/submissions/89116b22-5a48-438f-aa9e-16f7c8e6ed75

import Definitions.hex_b5.hex_8a.Def_ULHC_Potential
import Definitions.hex_df.hex_9a.Def_ULHC_Arcs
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
namespace ULHC
theorem _root_.solution (c : Pt) : par (c.1 - 1, c.2 - 1) = par c := by
  unfold par; by_cases h : (c.1 + c.2) % 2 = 1 <;> simp [h] <;> omega
end ULHC
