-- Prove2me | solution 1 for GlobalTheory.T.card_levelDatum_group_mul_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:09:01.577631+00:00
-- url     : https://prove2.me/submissions/d4ca13a1-f0ed-4f1a-90b4-542b537637de

import Mathlib
import Definitions.hex_a1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardLevelDatumGroupMulPow
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_ab.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CardLevelDatumGroupMulPowStatement
import Theorems.hex_bd.hex_fe.Thm_GlobalTheory_BadShare_lev_card


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ L : Lev g N, Nat.card {u // L.Mem u} * g ^ (if L.sharp = true then L.k else 0) = g ^ (N * (N - 1) / 2) := by
  first | exact @GlobalTheory.BadShare.lev_card | exact GlobalTheory.BadShare.lev_card | (intros; apply GlobalTheory.BadShare.lev_card <;> assumption)
end _root_.GlobalTheory.T
