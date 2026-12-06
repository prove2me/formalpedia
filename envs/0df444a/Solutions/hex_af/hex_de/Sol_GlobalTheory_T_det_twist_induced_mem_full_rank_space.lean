-- Prove2me | solution 1 for GlobalTheory.T.det_twist_induced_mem_full_rank_space
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:19:01.263887+00:00
-- url     : https://prove2.me/submissions/0811b680-909d-4be8-88d0-0c477868edbb

import Mathlib
import Definitions.hex_40.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistInducedMemFullRankSpace
import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_09.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetTwistInducedMemFullRankSpaceStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_3b.hex_ba.Thm_GlobalTheory_IndJacBlock_Bwd_bwd
import Theorems.hex_ba.hex_7a.Thm_GlobalTheory_IndJacBlock_block_size_pair_sum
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
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n d : ℕ) (hnd : n ≤ d) (ν : kˣ →* ℂˣ)
    (F : IndSp (pairPlace (b2 n d) (block_size_pair_sum hnd)) (ofChar (pairChar k (b2 n d) (chi2 k ν)))),
    GlobalTheory.FullRankCoinv.IndTwist.detTw d (-((n : ℂ) / 2)) F.1.1 ∈ GlobalTheory.FullRankCoinv.indSp k n d ν := by
  first | exact @GlobalTheory.IndJacBlock.Bwd.bwd | exact GlobalTheory.IndJacBlock.Bwd.bwd | (intros; apply GlobalTheory.IndJacBlock.Bwd.bwd <;> assumption)
end _root_.GlobalTheory.T
