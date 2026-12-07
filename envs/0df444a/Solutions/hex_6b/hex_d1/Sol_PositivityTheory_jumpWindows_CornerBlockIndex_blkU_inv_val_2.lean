-- Prove2me | solution 2 for PositivityTheory.jumpWindows.CornerBlockIndex.blkU_inv_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:52:47.040982+00:00
-- url     : https://prove2.me/submissions/8838098f-3da5-4ba5-ae96-4862db53af32

import Definitions.hex_af.hex_8a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_RowS
import Definitions.hex_67.hex_58.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_BlkUInvVal
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.CornerBlockIndex
variable {ι : Type} {a m : ℕ}
variable [Fintype ι]
theorem solution (hm : m + 1 < a) (y : V ι a m) :
    (blkU y : GL (Fin a) (ι → ℂ))⁻¹.val = 1 - Matrix.of (Lb hm y) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
