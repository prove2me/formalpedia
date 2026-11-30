-- Prove2me | solution 1 for GlobalTheory.BadShare.RxStep.edge_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:30:56.503941+00:00
-- url     : https://prove2.me/submissions/1ca44b7f-4c99-478c-9d6b-c8c4b8f87033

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
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.RxStep
theorem _root_.solution (L : Lev g N) (h : L.sharp = true) (a b : Fin N) : L.Edge a b ↔
    (((b : ℕ) = a + 1 ∧ (a : ℕ) + 1 ≠ L.s ∧ ¬ (0 < L.k ∧ (a : ℕ) + 1 = L.s + L.k)) ∨
      ((a : ℕ) + 1 = L.s ∧ (b : ℕ) = L.s + L.k)) := by
  unfold Lev.Edge; rw [if_pos h]
end GlobalTheory.BadShare.RxStep
