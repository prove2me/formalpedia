-- Prove2me | solution 1 for ULHC.besideB_not_mid
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T04:02:28.129517+00:00
-- url     : https://prove2.me/submissions/b9254b0b-29a8-43ee-a8df-33142fae97df

import Definitions.hex_99.hex_12.Def_ULHC_ChainLinks
import Definitions.hex_b1.hex_d4.Def_ULHC_Complete
import Definitions.hex_ee.hex_47.Def_ULHC_NearCA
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
open Finset
namespace ULHC
theorem _root_.solution (c : Pt) (s : Side) (k : ℕ) {tf : Side} (ht : tf = s ∨ tf = s.opp) :
    ¬ IsMid c s k (back1 (nb (cellJ c s (k + 1)) (latB s)) tf) ∧
      ¬ IsMid c s k (front1 (nb (cellJ c s (k + 1)) (latB s)) tf) := by
  obtain ⟨p, q⟩ := c
  rcases ht with h0 | h0 <;> rw [h0] <;> constructor <;> rintro ⟨j, hj, hjk, h⟩ <;> cases s <;>
    simp [back1, front1, front2, nb, latB, cellJ, Side.opp] at h <;> omega
end ULHC
