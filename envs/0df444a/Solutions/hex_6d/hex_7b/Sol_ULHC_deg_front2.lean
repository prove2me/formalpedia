-- Prove2me | solution 1 for ULHC.deg_front2
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T01:47:54.754887+00:00
-- url     : https://prove2.me/submissions/86c56832-59be-4ca8-8a7d-eb4efaaad9cb

import Definitions.hex_75.hex_97.Def_ULHC_Iso
import Definitions.hex_a8.hex_a6.Def_ULHC_Strip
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
open Finset
variable (c : Pt) (s : Side)
namespace ULHC
theorem _root_.solution (F : Finset Edge) :
    deg F (front2 c s) =
      ind F (lat2 c s) + ind F (front c s) + ind F (lat2 (nb c s) s) + ind F (outer2 c s) := by
  obtain ⟨x, y⟩ := c
  cases s <;> simp only [deg, front2, lat2, front, outer2, nb, sideEdge, eR, eL, eU, eD,
    lft, rgt, bot, top] <;> (try simp only [add_sub_cancel_right]) <;> omega
end ULHC
