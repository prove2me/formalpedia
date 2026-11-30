-- Prove2me | solution 1 for ThreeSum.SubsetStages.stageValue_succ
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-03T10:35:49.442852+00:00
-- url     : https://prove2.me/submissions/ac1f0fed-cac8-4e4d-a0bf-0050776fdca2

import Definitions.hex_a7.hex_f9.Def_Submission_ThreeSum_Subset
import Definitions.hex_1c.hex_e0.Def_Submission_ThreeSum_SubsetAddress
import Definitions.hex_5f.hex_c1.Def_Submission_ThreeSum_SubsetStages
import Theorems.hex_1f.hex_0b.Thm_ThreeSum_SubsetStages_nextCoord_not_mem
import Theorems.hex_09.hex_cd.Thm_ThreeSum_SubsetStages_suffix_succ
import Definitions.hex_35.hex_0e.Def_WeightedCache3SUM_Alias_790a7eeb73d26fe5


set_option autoImplicit false
open ThreeSum ThreeSum.SubsetStages
open Finset
namespace ThreeSum.SubsetStages
theorem _root_.solution {L j : ℕ} (f : Finset (Fin L) → ℤ) (hj : j < L) :
    stageValue f (j+1) = Subset.zetaStep (nextCoord j hj) (stageValue f j) := by
  funext S
  rw [stageValue,suffix_succ hj]
  exact Subset.partialZeta_insert f S (suffix L j) (nextCoord j hj) (nextCoord_not_mem hj)
end ThreeSum.SubsetStages
