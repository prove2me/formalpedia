-- Prove2me | solution 1 for GlobalTheory.BadShare.FirstRows.chi_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T10:16:00.789149+00:00
-- url     : https://prove2.me/submissions/b8d7587c-451b-41cf-981b-48a04701f4d6

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_94.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WhittakerTranslatesCornerLinearIndependentStatement
import Definitions.hex_99.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MonomialEqOfUpperUnipotentDoubleCosetStatement
import Definitions.hex_37.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsRelevantBruhatCellsLevelDatumStatement
import Definitions.hex_54.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankGeOfGenericFreeRowsFirst

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare GlobalTheory.BadShare.FirstRows
variable {g : ℕ} [Fact g.Prime] {N : ℕ}
namespace GlobalTheory.BadShare.FirstRows
theorem _root_.solution (L : Lev g N) (u : GG g N) : L.chi u ≠ 0 := by
  intro h
  unfold Lev.chi at h
  have := AddChar.map_add_eq_mul L.ψ (∑ a, ∑ b, if L.Edge a b then (L.co a : ZMod g) * u.val a b else 0)
    (-(∑ a, ∑ b, if L.Edge a b then (L.co a : ZMod g) * u.val a b else 0))
  rw [h] at this
  simp at this
end GlobalTheory.BadShare.FirstRows
