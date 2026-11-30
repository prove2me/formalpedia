-- Prove2me | solution 1 for ULHC.front_out
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:23:54.535941+00:00
-- url     : https://prove2.me/submissions/0b19d831-06c0-457e-b2a1-6ff6fdc5ed36

import Definitions.hex_26.hex_91.Def_ULHC_Phase
import Definitions.hex_ef.hex_96.Def_ULHC_Phase2
import Theorems.hex_58.hex_02.Thm_ULHC_par_cellJ
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_28.hex_52.Thm_ULHC_outArc_eq
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset Classical
variable {F : Finset Edge} {c : Pt} {s : Side} {o : Bool}
namespace ULHC
theorem _root_.solution (hp : ParOK c s o) (j : ℕ)
    (hf : front (cellJ c s j) s ∈ F ↔ j % 2 = 1) : outArc F (cellJ c s j) s = o := by
  rw [outArc_eq, par_cellJ, hp]
  have : decide (sideEdge (cellJ c s j) s ∈ F) = decide (j % 2 = 1) := by
    simp only [front] at hf; simp [hf]
  rw [this]
  cases hs : s.horiz <;> cases o <;> rcases Nat.mod_two_eq_zero_or_one j with h | h <;>
    simp [h]
end ULHC
