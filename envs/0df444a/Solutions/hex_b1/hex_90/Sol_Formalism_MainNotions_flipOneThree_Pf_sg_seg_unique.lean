-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sg_seg_unique
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:31:53.634389+00:00
-- url     : https://prove2.me/submissions/431a1f1f-c6cf-4b9f-8b56-1694927fa254

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_98.hex_86.Def_Formalism_SharpRestriction_GrowthBounds_TopChoiceBounds
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Theorems.hex_45.hex_61.Thm_Formalism_MainNotions_flipOneThree_Pf_sg_cdist
import Theorems.hex_7f.hex_af.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_min
import Theorems.hex_3a.hex_64.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_mono
import Theorems.hex_7e.hex_88.Thm_Formalism_MainNotions_G_TopChoiceBounds_bs_start_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.TopChoiceBounds
variable {n' : ℕ}
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution (TT : Finset (Fin n')) (h2 : 2 ≤ numSeg TT) (j j' : Fin (numSeg TT)) (i : Fin (segS TT j))
    (i' : Fin (segS TT j')) (h : segPos TT j i = segPos TT j' i') : j = j' := by
  by_contra hne
  have hs : segStart TT j ≠ segStart TT j' := fun e => hne ((bs_mono TT).injective e)
  have m1 := bs_min TT h2 j (segStart TT j') (bs_start_mem TT j').1 (bs_start_mem TT j').2 hs.symm
  have m2 := bs_min TT h2 j' (segStart TT j) (bs_start_mem TT j).1 (bs_start_mem TT j).2 hs
  have hG1 : segG TT j = cdist (segStart TT j) (segNext TT j) := by
    unfold segG
    rw [if_neg (by omega)]
  have hG2 : segG TT j' = cdist (segStart TT j') (segNext TT j') := by
    unfold segG
    rw [if_neg (by omega)]
  have A := (sg_pos_spec TT j i).2.2.2.2
  have B := (sg_pos_spec TT j' i').2.2.2.2
  rw [h, hG1] at A
  rw [hG2] at B
  have X1 := lt_of_lt_of_le A m1.2
  have X2 := lt_of_lt_of_le B m2.2
  have ha := (segStart TT j).isLt
  have hb := (segStart TT j').isLt
  have hp := (segPos TT j' i').isLt
  rw [sg_cdist, sg_cdist] at X1 X2
  split_ifs at X1 X2 <;> omega
end Formalism.MainNotions.flipOneThree.Pf
