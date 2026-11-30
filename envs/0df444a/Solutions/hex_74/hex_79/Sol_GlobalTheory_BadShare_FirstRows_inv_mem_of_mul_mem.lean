-- Prove2me | solution 1 for GlobalTheory.BadShare.FirstRows.inv_mem_of_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:18:08.301641+00:00
-- url     : https://prove2.me/submissions/3a3e0ae6-4de8-4b8e-9ca8-6119f33358fe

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
namespace GlobalTheory.BadShare.FirstRows
theorem _root_.solution {G : Type} [Group G] [Finite G] (S : G → Prop) (h1 : S 1)
    (hm : ∀ u v, S u → S v → S (u * v)) (u : G) (hu : S u) : S u⁻¹ := by
  have hp : ∀ n : ℕ, S (u ^ n) := by
    intro n
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ]; exact hm _ _ ih hu
  have : u⁻¹ = u ^ (orderOf u - 1) := by
    rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos u), pow_orderOf_eq_one]
  rw [this]; exact hp _
end GlobalTheory.BadShare.FirstRows
