-- Prove2me | solution 1 for ULHC.ulhc_main
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T06:55:08.207144+00:00
-- url     : https://prove2.me/submissions/22354775-079b-4767-a941-f27e5ed8142e

import Definitions.hex_23.hex_d9.Def_ULHC_PathComplete
import Definitions.hex_fe.hex_26.Def_ULHC_Timed_Alg
import Definitions.hex_b0.hex_83.Def_ULHC_Main
import Theorems.hex_3f.hex_d8.Thm_ULHC_Conn_trans
import Theorems.hex_6a.hex_01.Thm_ULHC_DWalk_trans
import Theorems.hex_b3.hex_ce.Thm_ULHC_T_ulhcT_ret
import Theorems.hex_e4.hex_13.Thm_ULHC_T_ulhcT_time_le
import Theorems.hex_22.hex_7a.Thm_ULHC_ulhcCost_le
import Theorems.hex_b9.hex_95.Thm_ULHC_ulhc_correct
attribute [local simp] ULHC.T.ulhcT_ret



set_option autoImplicit true
open ULHC
namespace ULHC
theorem _root_.solution {V : Finset Pt} (hs : Solid V) :
    ((T.ulhcT V).ret = true ↔ ∃ H, Deg2 V H ∧ ncomp V H = 1) ∧
      (T.ulhcT V).time ≤ 500000000 * (V.card + 1) ^ 12 := by
  refine ⟨?_, (T.ulhcT_time_le V).trans (ulhcCost_le V)⟩
  rw [T.ulhcT_ret]
  exact ulhc_correct hs
end ULHC
