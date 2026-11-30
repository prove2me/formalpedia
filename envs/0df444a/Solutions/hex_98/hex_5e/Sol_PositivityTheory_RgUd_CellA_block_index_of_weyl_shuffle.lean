-- Prove2me | solution 1 for PositivityTheory.RgUd.CellA.block_index_of_weyl_shuffle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T13:18:36.686084+00:00
-- url     : https://prove2.me/submissions/411f58ea-d59d-474f-b501-0cf975ca621e

import Mathlib
import Definitions.hex_10.hex_8e.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_LevZZero
import Definitions.hex_31.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_OpenCellDecomposition_OpenCellUnipotents_BlockIndexOfWeylShuffle
import Theorems.hex_19.hex_6f.Thm_PositivityTheory_RgUd_CellA_blk_two
import Theorems.hex_27.hex_84.Thm_PositivityTheory_RgUd_CellA_weyl_shuffle_val
import Theorems.hex_ea.hex_da.Thm_PositivityTheory_RgUd_CellA_hdd


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.CompanionTheory.Rodier
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.CellA
variable {r m : ℕ}
namespace PositivityTheory.RgUd.CellA
theorem _root_.solution (j : Fin (r + m)) :
    blk (stdBlocks (dd r m) (hdd r m)) (w2 r m j) = if (j : ℕ) < m then 1 else 0 := by
  rw [blk_two, weyl_shuffle_val]
  have := j.2
  split_ifs <;> omega
end PositivityTheory.RgUd.CellA
