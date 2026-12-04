-- Prove2me | solution 1 for GlobalTheory.T.nontrivial_character_uniformizer_or_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T20:40:18.122628+00:00
-- url     : https://prove2.me/submissions/20ac165e-a55b-49cd-9daa-8b58396cb3ee

import Mathlib
import Definitions.hex_51.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialCharacterUniformizerOrUnit
import Mathlib
import Definitions.hex_76.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaledBoxRadiiAtEntry
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialCharacterUniformizerOrUnitStatement
import Theorems.hex_f6.hex_83.Thm_GlobalTheory_AutMult_IsTensorMap_apply
import Theorems.hex_26.hex_73.Thm_GlobalTheory_CharSplit_ne_one_unif_or_unit


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Matrix GlobalTheory.SplitFlip GlobalTheory.FullRankCoinv GlobalTheory.RankCoinv GlobalTheory.NormalCore
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (ν : kˣ →* ℂˣ) (ϖ : kˣ), IsUnif ϖ → ν ≠ 1 → ν ϖ ≠ 1 ∨ ∃ u : kˣ, valuation k (u : k) = 1 ∧ ν u ≠ 1 := by
  first | exact @GlobalTheory.CharSplit.ne_one_unif_or_unit | exact GlobalTheory.CharSplit.ne_one_unif_or_unit | (intros; apply GlobalTheory.CharSplit.ne_one_unif_or_unit <;> assumption)
end _root_.GlobalTheory.T
