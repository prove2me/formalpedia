-- Prove2me | solution 1 for GlobalTheory.T.unipotent_radical_three_block_standard
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T03:45:37.408315+00:00
-- url     : https://prove2.me/submissions/9dba74a0-038d-4dda-9c42-a2804d087fee

import Mathlib
import Definitions.hex_29.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalThreeBlockStandard
import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_22.hex_40.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentRadicalThreeBlockStandardStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_3a.hex_8c.Thm_GlobalTheory_UnipRadThree_isUnipStd_of_mem_unipRad
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.LeviBlockExponent GlobalTheory.IndJacBlock
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] (d : ℕ) (h2 : 2 ≤ d) (u : GL (Fin d) k),
    u ∈ unipRad k (place3 h2) → GlobalTheory.JacBlock₂.IsUnipStd u := by
  first | exact @GlobalTheory.UnipRadThree.isUnipStd_of_mem_unipRad | exact GlobalTheory.UnipRadThree.isUnipStd_of_mem_unipRad | (intros; apply GlobalTheory.UnipRadThree.isUnipStd_of_mem_unipRad <;> assumption)
end _root_.GlobalTheory.T
