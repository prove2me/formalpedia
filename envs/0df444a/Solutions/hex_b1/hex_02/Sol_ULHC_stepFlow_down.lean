-- Prove2me | solution 1 for ULHC.stepFlow_down
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T02:03:08.177022+00:00
-- url     : https://prove2.me/submissions/8c0e26e9-b797-4b41-8063-9627579d0dc7

import Definitions.hex_6d.hex_d4.Def_ULHC_D
import Definitions.hex_35.hex_10.Def_ULHC_Conn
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
theorem _root_.solution (u : Pt) :
    stepFlow u (u.1, u.2 - 1) = fun e => - oneE ⟨.v, (u.1, u.2 - 1)⟩ e := by
  obtain ⟨u1, u2⟩ := u
  funext e; obtain ⟨d, p1, p2⟩ := e
  cases d <;> simp [stepFlow, oneE, Edge.q] <;> omega
end ULHC
