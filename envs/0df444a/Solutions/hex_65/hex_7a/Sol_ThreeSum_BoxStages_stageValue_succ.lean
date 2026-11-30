-- Prove2me | solution 1 for ThreeSum.BoxStages.stageValue_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:44:59.352089+00:00
-- url     : https://prove2.me/submissions/6f4bbfb2-6cc8-467d-a8a8-779d758475ce

import Definitions.hex_5f.hex_c1.Def_Submission_ThreeSum_SubsetStages
import Definitions.hex_21.hex_29.Def_Submission_ThreeSum_SparseBoxes
import Definitions.hex_af.hex_35.Def_Submission_ThreeSum_BoxStages
import Theorems.hex_18.hex_64.Thm_ThreeSum_BoxStages_nextCoord_not_mem
import Theorems.hex_1b.hex_06.Thm_ThreeSum_BoxStages_prefix_succ
import Theorems.hex_1f.hex_0b.Thm_ThreeSum_SubsetStages_nextCoord_not_mem
import Definitions.hex_35.hex_0e.Def_WeightedCache3SUM_Alias_790a7eeb73d26fe5


set_option autoImplicit false
open ThreeSum ThreeSum.BoxStages
open Finset
namespace ThreeSum.BoxStages
theorem _root_.solution {L j : ℕ} (f : Finset (Fin L) → ℤ) (hj : j < L) :
    stageValue f (j+1) = Subset.zetaStep (nextCoord j hj) (stageValue f j) := by
  funext S
  rw [stageValue,prefix_succ hj]
  exact Subset.partialZeta_insert f S (initialCoords L j) (nextCoord j hj) (nextCoord_not_mem hj)
end ThreeSum.BoxStages
