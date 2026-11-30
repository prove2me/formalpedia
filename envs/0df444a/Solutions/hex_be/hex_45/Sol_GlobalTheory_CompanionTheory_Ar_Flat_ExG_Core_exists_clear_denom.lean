-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core.exists_clear_denom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:38:48.170133+00:00
-- url     : https://prove2.me/submissions/21274bb6-4cc8-4825-af37-2537135c2de9

import Mathlib
import Definitions.hex_66.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigCoordApply
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DvrAlphaDeterminantOrder
import Definitions.hex_c7.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ValuationLatticeMatrixReduction
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open scoped NNReal
open NumberField GlobalTheory.IndefiniteRowSideFullHecke.QuotientEigenDifference GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.ExG GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
variable {C : Type} [Field C] {w : Valuation C ℝ≥0} {S W : Type} [AddCommGroup W] [Module C W]
namespace GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
theorem _root_.solution {N : ℕ} (y : Fin N → C) :
    ∃ c : w.valuationSubring, c ≠ 0 ∧ ∀ i, (c : C) * y i ∈ w.valuationSubring := by
  have h1 : ∀ i, ∃ c : w.valuationSubring, c ≠ 0 ∧ (c : C) * y i ∈ w.valuationSubring := by
    intro i
    rcases w.valuationSubring.mem_or_inv_mem (y i) with h | h
    · exact ⟨1, one_ne_zero, by simpa using h⟩
    · by_cases h0 : y i = 0
      · exact ⟨1, one_ne_zero, by simp [h0, zero_mem]⟩
      · refine ⟨⟨_, h⟩, fun e => h0 ?_, ?_⟩
        · simpa using congrArg (Subtype.val) e
        · simp [h0, one_mem]
  choose c hc hcy using h1
  refine ⟨∏ i, c i, Finset.prod_ne_zero_iff.2 fun i _ => hc i, fun i => ?_⟩
  rw [← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i)]
  push_cast
  rw [mul_comm (c i : C), mul_assoc]
  refine mul_mem ?_ (hcy i)
  exact_mod_cast (∏ j ∈ Finset.univ.erase i, c j).2
end GlobalTheory.CompanionTheory.Ar.Flat.ExG.Core
