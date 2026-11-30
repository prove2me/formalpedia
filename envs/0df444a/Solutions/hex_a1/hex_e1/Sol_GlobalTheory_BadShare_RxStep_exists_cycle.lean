-- Prove2me | solution 1 for GlobalTheory.BadShare.RxStep.exists_cycle
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:35:26.173068+00:00
-- url     : https://prove2.me/submissions/7d85468a-18f1-4299-98d8-70ba985b0268

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_4f.hex_82.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RepresentationRootSubgroupExchangeStatement
import Definitions.hex_53.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankLeRootExchange

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
noncomputable section
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.RxStep
namespace GlobalTheory.BadShare.RxStep
theorem _root_.solution {N : ℕ} (i k : ℕ) (h : i + k < N) :
    ∃ σ : Equiv.Perm (Fin N), ∀ a : Fin N, (σ a : ℕ) =
      if (a : ℕ) < i then (a : ℕ) else if (a : ℕ) < i + k then a + 1 else if (a : ℕ) = i + k then i else a := by
  refine ⟨⟨fun a => ⟨if (a : ℕ) < i then (a : ℕ) else if (a : ℕ) < i + k then a + 1 else if (a : ℕ) = i + k then i else a, ?_⟩,
    fun a => ⟨if (a : ℕ) < i then (a : ℕ) else if (a : ℕ) = i then i + k else if (a : ℕ) ≤ i + k then a - 1 else a, ?_⟩,
    ?_, ?_⟩, fun a => rfl⟩
  · have := a.2; split_ifs <;> omega
  · have := a.2; split_ifs <;> omega
  · intro a; apply Fin.ext; simp only; split_ifs <;> omega
  · intro a; apply Fin.ext; simp only; split_ifs <;> omega
end GlobalTheory.BadShare.RxStep
