-- Prove2me | solution 1 for GlobalTheory.BadShare.rk_lev_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T13:38:05.943397+00:00
-- url     : https://prove2.me/submissions/04c16faa-1a60-4474-8bab-f976413eddb0

import Mathlib
import Definitions.hex_00.hex_09.Def_Development_AbelianVarietyTheory_Definitions_Foundations_StandardFiveNontrivial
import Definitions.hex_64.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelDatumIdempotentEqOfSameShapeStatement
import Definitions.hex_81.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubgroupCharacterIdempotentPropertiesStatement
import Definitions.hex_f1.hex_38.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankGeOfGenericFreeRowsFirstStatement
import Definitions.hex_76.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumSubgroupCharacterPropertiesStatement
import Definitions.hex_6a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_LevelDatumIdempotentRankLeRootExchangeStatement
import Definitions.hex_b0.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RankLevelIdempotentLowerBoundGeneric
import Theorems.hex_01.hex_6e.Thm_GlobalTheory_BadShare_one_le_rk_of_not_sharp
import Theorems.hex_ee.hex_9b.Thm_GlobalTheory_BadShare_rk_lower_of_sharp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial Classical GlobalTheory.BadShare
open GlobalTheory GlobalTheory.BadShare
namespace GlobalTheory.BadShare
theorem _root_.solution : ∀ (g : ℕ) [Fact g.Prime] (N : ℕ), ∀ (M : Type) [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (ρ : Representation ℂ (GG g N) M), IsGeneric ρ → ∀ L : Lev g N, (1 - 1 / (g : ℝ)) * (g : ℝ) ^ (if L.sharp = true then L.k else 0) ≤ (rk ρ L.e : ℝ) := by
  intro g _ N M _ _ _ ρ hρ L
  by_cases h : L.sharp = true
  · rw [if_pos h]
    exact rk_lower_of_sharp g N M ρ hρ L.s L h rfl
  · rw [if_neg h, pow_zero, mul_one]
    have h1 : (1 : ℝ) ≤ rk ρ L.e := by
      exact_mod_cast one_le_rk_of_not_sharp g N M ρ hρ L (by simpa using h)
    have h2 : (0 : ℝ) ≤ 1 / (g : ℝ) := by positivity
    linarith
end GlobalTheory.BadShare
