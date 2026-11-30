-- Prove2me | solution 1 for ULHC.stripScanCost_le
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:22:33.958521+00:00
-- url     : https://prove2.me/submissions/3d95788a-9022-4f60-aeba-23cdb82026c3

import Definitions.hex_1b.hex_8c.Def_ULHC_CostConn
import Definitions.hex_3d.hex_0f.Def_ULHC_AlgComplete
import Definitions.hex_6c.hex_ce.Def_ULHC_CostStrips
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
namespace ULHC
theorem _root_.solution (V : Finset Pt) (F : Finset Edge) (c : Pt) (s : Side) :
    ∀ k j, stripScanCost V F c s k j ≤ 20 * (k + 1) := by
  intro k
  induction k with
  | zero => intro j; simp [stripScanCost]
  | succ k ih =>
    intro j
    simp only [stripScanCost]
    have := ih (j + 1)
    split_ifs <;> omega
end ULHC
