-- Prove2me | solution 1 for MixedPB.mixed_execution_representation_monotone
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T07:45:38.617757+00:00
-- url     : https://prove2.me/submissions/66dcf314-16a9-4e39-83be-9447981a39ee

import Theorems.hex_4c.hex_90.Thm_MixedPB_mixed_stage_nested
import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation

set_option autoImplicit false

namespace MixedPB
namespace MixedRepMono

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma rep_mono (I : Instance n P) {S T : Finset P} (h : S ⊆ T) :
    representedVoters I S ⊆ representedVoters I T := by
  intro i hi
  simp only [representedVoters, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
  obtain ⟨p, hp⟩ := hi
  rw [Finset.mem_inter] at hp
  exact ⟨p, Finset.mem_inter.mpr ⟨hp.1, h hp.2⟩⟩

lemma frac_mono (I : Instance n P) {S T : Finset P} (h : S ⊆ T) :
    representedFraction I S ≤ representedFraction I T := by
  unfold representedFraction
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_le_card (rep_mono I h)

end MixedRepMono
end MixedPB

open MixedPB MixedPB.MixedRepMono in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rules : List (VotingRule n P)) (budgets : List ℝ)
    (P₀ Pstar : Finset P) (R : VotingRule n P) (B : ℝ) (pre post : Finset P)
    (h : IsMixedExecution I rules budgets P₀ Pstar)
    (hs : HasStage I rules budgets P₀ Pstar R B pre post) :
    representedVoters I P₀ ⊆ representedVoters I pre ∧
    representedVoters I pre ⊆ representedVoters I post ∧
    representedVoters I post ⊆ representedVoters I Pstar ∧
    representedFraction I P₀ ≤ representedFraction I pre ∧
    representedFraction I pre ≤ representedFraction I post ∧
    representedFraction I post ≤ representedFraction I Pstar := by
  obtain ⟨h1, h2, h3, -, -⟩ := mixed_stage_nested I rules budgets P₀ Pstar R B pre post h hs
  exact ⟨rep_mono I h1, rep_mono I h2, rep_mono I h3,
    frac_mono I h1, frac_mono I h2, frac_mono I h3⟩
