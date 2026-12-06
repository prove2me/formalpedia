-- Prove2me | solution 1 for GlobalTheory.T.induced_det_twist_pair_character
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T04:14:26.3567+00:00
-- url     : https://prove2.me/submissions/e8114c70-2f20-4ee3-942b-0fb703883248

import Mathlib
import Definitions.hex_b0.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedDetTwistPairCharacter
import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_aa.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedDetTwistPairCharacterStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_fe.hex_90.Thm_GlobalTheory_CuspRep_CuspSub_HasCentral_apply
import Theorems.hex_ba.hex_7a.Thm_GlobalTheory_IndJacBlock_block_size_pair_sum
import Theorems.hex_8d.hex_f2.Thm_GlobalTheory_IndJacBlock_exists_indSp_detTw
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
    (n d : ℕ) (hnd : n ≤ d) (ν : kˣ →* ℂˣ), ∀ f ∈ GlobalTheory.FullRankCoinv.indSp k n d ν,
    ∃ F : IndSp (pairPlace (b2 n d) (block_size_pair_sum hnd)) (ofChar (pairChar k (b2 n d) (chi2 k ν))),
      F.1.1 = GlobalTheory.FullRankCoinv.IndTwist.detTw d ((n : ℂ) / 2) f := by
  first | exact @GlobalTheory.IndJacBlock.exists_indSp_detTw | exact GlobalTheory.IndJacBlock.exists_indSp_detTw | (intros; apply GlobalTheory.IndJacBlock.exists_indSp_detTw <;> assumption)
end _root_.GlobalTheory.T
