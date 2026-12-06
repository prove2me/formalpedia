-- Prove2me | solution 1 for GlobalTheory.IndJacBlock.exists_indSp_detTw
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T04:03:43.651014+00:00
-- url     : https://prove2.me/submissions/aae4e8dd-44ce-4b7c-95b3-d147a7594cb2

import Mathlib
import Definitions.hex_17.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusThreeBlockApply
import Definitions.hex_b0.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InducedDetTwistPairCharacter
import Theorems.hex_67.hex_a1.Thm_GlobalTheory_IndJacBlock_Fwd_exists_detTw_pair
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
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
noncomputable section
open GlobalTheory GlobalTheory.IndJacBlock
namespace GlobalTheory.IndJacBlock
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (n d : ℕ) (hnd : n ≤ d) (ν : kˣ →* ℂˣ), ∀ f ∈ GlobalTheory.FullRankCoinv.indSp k n d ν,
    ∃ F : IndSp (pairPlace (b2 n d) (block_size_pair_sum hnd)) (ofChar (pairChar k (b2 n d) (chi2 k ν))),
      F.1.1 = GlobalTheory.FullRankCoinv.IndTwist.detTw d ((n : ℂ) / 2) f := by
  intro k _ _ _ _ n d hnd ν f hf
  exact Fwd.exists_detTw_pair (b2 n d) d (block_size_pair_sum hnd) ν (chi2 k ν) rfl rfl f hf
end GlobalTheory.IndJacBlock
