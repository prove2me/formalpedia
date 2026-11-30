-- Prove2me | solution 1 for ULHC.chainOK_besideA
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:15:14.034908+00:00
-- url     : https://prove2.me/submissions/785bf2df-cdad-442d-a839-14ff3ea414df

import Definitions.hex_0d.hex_ee.Def_ULHC_Reverse
import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_b1.hex_d4.Def_ULHC_Complete
import Theorems.hex_77.hex_b2.Thm_ULHC_endCell_mk
import Theorems.hex_aa.hex_ee.Thm_ULHC_Edge_hi_mk
import Theorems.hex_d4.hex_06.Thm_ULHC_Edge_lo_h
import Theorems.hex_b4.hex_dc.Thm_ULHC_Edge_lo_v
import Theorems.hex_38.hex_10.Thm_ULHC_Edge_q_h
import Theorems.hex_e2.hex_d0.Thm_ULHC_Edge_q_v
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_0c.hex_33.Thm_ULHC_cellJ_zero
import Theorems.hex_94.hex_53.Thm_ULHC_lat1_eq
import Theorems.hex_78.hex_a3.Thm_ULHC_shared_unique
attribute [local simp] ULHC.Edge.hi_mk
attribute [local simp] ULHC.Edge.lo_h
attribute [local simp] ULHC.Edge.lo_v
attribute [local simp] ULHC.Edge.q_h
attribute [local simp] ULHC.Edge.q_v



set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution (c : Pt) (s : Side) (k : ℕ) :
    ChainOK ⟨c, s, k + 2⟩ ⟨nb (cellJ c s (k + 1)) (latA s), s, 1⟩ := by
  intro j hj z hz hze
  simp only at hj
  obtain rfl : j = 0 := by omega
  rw [cellJ_zero] at hz
  rw [endCell_mk] at hze ⊢
  refine ⟨rfl, Or.inl ?_⟩
  rw [shared_unique rfl hze hz, lat1_eq]
end ULHC
