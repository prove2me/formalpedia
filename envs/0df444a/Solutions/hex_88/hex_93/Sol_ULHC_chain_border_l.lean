-- Prove2me | solution 1 for ULHC.chain_border_l
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T06:19:54.573183+00:00
-- url     : https://prove2.me/submissions/f3eed55a-accf-4fe8-9503-c861fb56f4a7

import Definitions.hex_5e.hex_0f.Def_ULHC_V2
import Definitions.hex_da.hex_e4.Def_ULHC_Chain
import Theorems.hex_3b.hex_0f.Thm_ULHC_separation
import Theorems.hex_14.hex_d5.Thm_ULHC_sidesIn_EB_even_l
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset Classical
variable {V : Finset Pt} {F : Finset Edge}
namespace ULHC
theorem _root_.solution (hs : Solid V) (hF : Deg2 V F) (x0 : Pt)
    (hconn : ∀ z ∈ V, Conn (GE V) x0 z) (c0 : Pt)
    (hC : ∀ c ∈ chainCells V F c0, NotTypeIII V F c) :
    ∃ P : Finset Pt, Border V F P ∧ ∀ e, IsEdge V e → (Cut P e ↔ e ∈ EB V F c0) := by
  apply separation (EB V F c0) hs (sidesIn_EB_even_l hF c0 hC) hF.1
  · intro e he
    simp only [EB, Finset.mem_filter] at he
    exact he.2.1.2.1
  · exact hconn
end ULHC
