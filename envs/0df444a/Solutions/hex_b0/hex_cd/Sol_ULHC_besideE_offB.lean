-- Prove2me | solution 1 for ULHC.besideE_offB
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-24T05:20:20.566585+00:00
-- url     : https://prove2.me/submissions/fdff006e-3aeb-4f7d-b6c1-24d9d92eaf9a

import Definitions.hex_ee.hex_47.Def_ULHC_NearCA
import Definitions.hex_f7.hex_95.Def_ULHC_LinkGraph
import Definitions.hex_3d.hex_0f.Def_ULHC_AlgComplete
import Definitions.hex_23.hex_d9.Def_ULHC_PathComplete
import Theorems.hex_b4.hex_d4.Thm_ULHC_NoTypeIII_at
import Theorems.hex_db.hex_33.Thm_ULHC_besideB_not_mem
import Theorems.hex_31.hex_3d.Thm_ULHC_cellJ_add
import Theorems.hex_fa.hex_f2.Thm_ULHC_cellJ_nb_comm
import Theorems.hex_0c.hex_33.Thm_ULHC_cellJ_zero


set_option autoImplicit true
open ULHC
open Finset
namespace ULHC
theorem _root_.solution (c : Pt) (d : Side) (k : ℕ) {j : ℕ} (hj : 1 ≤ j) {y : Edge}
    (hy : y ∈ cellE (cellJ (nb (cellJ c d (k + 1)) (latB d)) d j)) :
    ∀ i ≤ k + 1, y ∉ cellE (cellJ c d i) := by
  intro i hi
  rw [cellJ_nb_comm, cellJ_add] at hy
  exact besideB_not_mem c d (j := 0) (show i < k + 1 + j by omega) (by rw [cellJ_zero]; exact hy)
end ULHC
