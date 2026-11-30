-- Prove2me | solution 1 for FD1D.refreshAssignment_preserves_later
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T14:24:44.610461+00:00
-- url     : https://prove2.me/submissions/b50ea328-9924-4fcd-a014-80376d3e3933

import Definitions.hex_2f.hex_63.Def_FD1D_FinalArithmetic
import Definitions.hex_f8.hex_0a.Def_FD1D_Refresh
import Theorems.hex_ff.hex_a5.Thm_FD1D_refreshAssignment_apply_of_le

set_option autoImplicit true
open FD1D
noncomputable section
open scoped BigOperators
namespace FD1D
theorem _root_.solution {ι : Type*} {m k : ℕ}
    (initial replenishment : Assignment ι m) (j : Fin m)
    (hj : k < j.val) :
    refreshAssignment initial replenishment (k + 1) j =
      refreshAssignment initial replenishment k j := by
  rw [refreshAssignment_apply_of_le initial replenishment j (by omega)]
  exact (refreshAssignment_apply_of_le initial replenishment j hj.le).symm
end FD1D
