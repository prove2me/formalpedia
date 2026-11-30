-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Unram.residue_card_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:29:08.932806+00:00
-- url     : https://prove2.me/submissions/6575d878-0d69-41e7-9528-a1b2aa660863

import Mathlib
import Definitions.hex_ca.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_TwistedFactors_IntegralUnitBaseChange_Development
import Definitions.hex_41.hex_30.Def_GroundTheory_LocalFields_Integers
import Definitions.hex_e3.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnramifiedDictionaryPartB
import Theorems.hex_c5.hex_51.Thm_GlobalTheory_CompanionTheory_Unram_lt_one_of_mem_maximal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel PositivityTheory.Rg.Tf.Loc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Unram
variable (E : Type) [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
namespace GlobalTheory.CompanionTheory.Unram
theorem _root_.solution : ∃ q : ℕ, valuation E (q : E) < 1 ∧
    ∀ x : 𝒪[E], valuation E (((x ^ q - x : 𝒪[E])) : E) < 1 := by
  classical
  haveI : Fintype (IsLocalRing.ResidueField 𝒪[E]) := Fintype.ofFinite _
  refine ⟨Fintype.card (IsLocalRing.ResidueField 𝒪[E]), ?_, ?_⟩
  · have hmem : ((Fintype.card (IsLocalRing.ResidueField 𝒪[E]) : ℕ) : 𝒪[E]) ∈ IsLocalRing.maximalIdeal 𝒪[E] := by
      rw [← IsLocalRing.residue_eq_zero_iff, map_natCast]
      exact FiniteField.cast_card_eq_zero _
    have := lt_one_of_mem_maximal E _ hmem
    simpa using this
  · intro x
    apply lt_one_of_mem_maximal E
    rw [← IsLocalRing.residue_eq_zero_iff, map_sub, map_pow, FiniteField.pow_card, sub_self]
end GlobalTheory.CompanionTheory.Unram
