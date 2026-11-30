-- Prove2me | solution 1 for ULHC.besideE_cell0A
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:20:35.413794+00:00
-- url     : https://prove2.me/submissions/c38417e9-7525-443f-9dc2-fe406c4e59bf

import Definitions.hex_ee.hex_47.Def_ULHC_NearCA
import Definitions.hex_f7.hex_95.Def_ULHC_LinkGraph
import Definitions.hex_3d.hex_0f.Def_ULHC_AlgComplete
import Definitions.hex_23.hex_d9.Def_ULHC_PathComplete
import Theorems.hex_92.hex_29.Thm_ULHC_Adj_symm
import Theorems.hex_a9.hex_3d.Thm_ULHC_Conn_symm
import Theorems.hex_3f.hex_d8.Thm_ULHC_Conn_trans
import Theorems.hex_6a.hex_01.Thm_ULHC_DWalk_trans
import Theorems.hex_bb.hex_4f.Thm_ULHC_PStep_symm
import Theorems.hex_ea.hex_6c.Thm_ULHC_besideA_not_mem
import Theorems.hex_0c.hex_33.Thm_ULHC_cellJ_zero
import Theorems.hex_94.hex_53.Thm_ULHC_lat1_eq
import Theorems.hex_78.hex_a3.Thm_ULHC_shared_unique


set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution (c : Pt) (d : Side) (k : ℕ) {y : Edge}
    (hy : y ∈ cellE (nb (cellJ c d (k + 1)) (latA d))) (hne : y ≠ lat1 (cellJ c d (k + 1)) d) :
    ∀ i ≤ k + 1, y ∉ cellE (cellJ c d i) := by
  intro i hi hyi
  by_cases hik : i ≤ k
  · exact besideA_not_mem c d (j := 0) (show i < k + 1 by omega) (by rw [cellJ_zero]; exact hy) hyi
  · obtain rfl : i = k + 1 := by omega
    exact hne ((shared_unique rfl hyi hy).trans (lat1_eq _ _).symm)
end ULHC
