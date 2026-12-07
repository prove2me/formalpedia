-- Prove2me | solution 2 for GlobalTheory.BadShare.RxStep.mem_sgOf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T17:15:45.657866+00:00
-- url     : https://prove2.me/submissions/13917af9-60f1-4f58-83bf-32d80163d498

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
theorem solution {G : Type} [Group G] [Finite G] (S : G → Prop) (h1 : S 1) (hm : ∀ u v, S u → S v → S (u * v))
    (u : G) : u ∈ sgOf S h1 hm ↔ S u := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
