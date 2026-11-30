-- Prove2me | solution 1 for GlobalTheory.PropWU.mass_not_hasPrimeFactor_le_five
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T03:44:23.241967+00:00
-- url     : https://prove2.me/submissions/10912a6c-a942-4ec1-a94d-5c2962d60d11

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_13.hex_3c.Def_Formalism_SharpRestriction_LevelLetterCocycles_StmtLocFOfCountsAll
import Definitions.hex_d0.hex_06.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OneSubTwoDivLeSquarefreeLabelMass
import Definitions.hex_6a.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassRootsNotDistinctLe
import Definitions.hex_53.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MassNotRootsAvoidLe
import Definitions.hex_82.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassHasDivisorOfDegreeLe
import Definitions.hex_f6.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SquarefreeLabelTorusMassNoLargePrimeFactorLe
import Definitions.hex_30.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_GoodSquarefreeLabelTuplesWeightGe
import Definitions.hex_b7.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InvFiveLogLeSumInvPrimesStatement
import Definitions.hex_1a.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeightedIdempotentLocalShareBadTuplesLe
import Theorems.hex_01.hex_36.Thm_GlobalTheory_PropWU_sum_inv_primes_between_ge
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_28.hex_7e.Thm_GlobalTheory_BadShare_card_perm_long_cycle
import Theorems.hex_07.hex_46.Thm_GlobalTheory_BadShare_card_perm_no_long_cycle
import Theorems.hex_e7.hex_2e.Thm_GlobalTheory_BadShare_mass_mono
import Theorems.hex_6e.hex_bd.Thm_GlobalTheory_T_mass_degType_le_card_cycleType_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial Classical
open GlobalTheory.BadShare
open GlobalTheory GlobalTheory.PropWU
namespace GlobalTheory.PropWU
theorem _root_.solution (g : ℕ) [Fact g.Prime] (N : ℕ) (hN : 100 ≤ N) :
    (GlobalTheory.BadShare.mass g N fun f => ¬ GlobalTheory.BadShare.HasPrimeFactor g N f) ≤ 1 - 1 / (5 * Real.log N) := by
  set S := (Finset.range (N + 1)).filter (fun p => p.Prime ∧ N < 2 * p ∧ p + 3 ≤ N) with hSdef
  have hS : ∀ p ∈ S, p.Prime ∧ N < 2 * p ∧ p + 3 ≤ N := fun p hp => (Finset.mem_filter.1 hp).2
  have h1 : (GlobalTheory.BadShare.mass g N fun f => ¬ GlobalTheory.BadShare.HasPrimeFactor g N f) ≤
      GlobalTheory.BadShare.mass g N fun f => ∀ p ∈ S, p ∉ GlobalTheory.BadShare.degType g f := by
    refine GlobalTheory.BadShare.mass_mono fun f _ hf p hp hd => hf ?_
    obtain ⟨h, hh, rfl⟩ := Multiset.mem_map.1 hd
    exact ⟨h, UniqueFactorizationMonoid.irreducible_of_normalized_factor h hh,
      UniqueFactorizationMonoid.dvd_of_mem_normalizedFactors hh, hS _ hp⟩
  have h2 := GlobalTheory.T.mass_degType_le_card_cycleType_div g N (fun s => ∀ p ∈ S, p ∉ s)
  have h3 := GlobalTheory.BadShare.card_perm_no_long_cycle N S fun p hp => (hS p hp).2.1
  have h4 := sum_inv_primes_between_ge N hN
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast N.factorial_pos
  have h5 : ∀ p ∈ S, ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => p ∈ σ.partition.parts).card : ℝ) =
      N.factorial * ((1 : ℝ) / p) := by
    intro p hp
    have e := GlobalTheory.BadShare.card_perm_long_cycle N p (hS p hp).2.1 (by have := (hS p hp).2.2; omega)
    have hp0 : (p : ℝ) ≠ 0 := by exact_mod_cast (hS p hp).1.ne_zero
    rw [← e]
    push_cast
    field_simp
  have h6 : ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) => ∀ p ∈ S, p ∉ σ.partition.parts).card : ℝ) +
      N.factorial * ∑ p ∈ S, (1 : ℝ) / p = N.factorial := by
    rw [Finset.mul_sum, ← Finset.sum_congr rfl h5]
    exact_mod_cast h3
  refine h1.trans (le_trans ?_ (sub_le_sub_left h4 1))
  refine le_trans (h2.trans_eq (by congr!)) (?_ : ((Finset.univ.filter fun σ : Equiv.Perm (Fin N) =>
    ∀ p ∈ S, p ∉ σ.partition.parts).card : ℝ) / (N.factorial : ℝ) ≤ _)
  rw [div_le_iff₀ hf]
  nlinarith [h6]
end GlobalTheory.PropWU
