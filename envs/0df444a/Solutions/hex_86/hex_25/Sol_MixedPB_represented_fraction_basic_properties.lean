-- Prove2me | solution 1 for MixedPB.represented_fraction_basic_properties
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:09:48.699719+00:00
-- url     : https://prove2.me/submissions/91f8b43b-8ba4-4863-98c8-0635e6529a99

import Definitions.hex_ba.hex_4c.Def_MixedPB_Representation
import Theorems.hex_af.hex_9f.Thm_MixedPB_greedy_cc_outcome_feasible_exhaustive_or_covering
set_option autoImplicit false
open MixedPB

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) :
    (∀ S, 0 ≤ representedFraction I S ∧ representedFraction I S ≤ 1) ∧
    (∀ S T : Finset P, S ⊆ T → representedFraction I S ≤ representedFraction I T) ∧
    (∀ S, representedFraction I S = 1 ↔ ∀ i, (I.approvals i ∩ S).Nonempty) ∧
    (∀ (B : ℝ) (P₀ Pstar : Finset P), IsGreedyCCOutcome I B P₀ Pstar →
      representedFraction I Pstar = 1 ∨ ExhaustiveAt I B Pstar) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hcard : ∀ S, ((representedVoters I S).card : ℝ) ≤ n := by
    intro S
    have := Finset.card_le_univ (representedVoters I S)
    rw [Fintype.card_fin] at this
    exact_mod_cast this
  have hone : ∀ S, representedFraction I S = 1 ↔ ∀ i, (I.approvals i ∩ S).Nonempty := by
    intro S
    unfold representedFraction
    rw [div_eq_one_iff_eq hn.ne']
    constructor
    · intro h i
      have hc : (representedVoters I S).card = n := by exact_mod_cast h
      have huniv : representedVoters I S = Finset.univ :=
        Finset.eq_univ_of_card _ (by rw [hc, Fintype.card_fin])
      have : i ∈ representedVoters I S := huniv ▸ Finset.mem_univ i
      simpa [representedVoters] using this
    · intro h
      have huniv : representedVoters I S = Finset.univ := by
        ext i; simp [representedVoters, h i]
      rw [huniv, Finset.card_univ, Fintype.card_fin]
  refine ⟨fun S => ⟨by unfold representedFraction; positivity, ?_⟩, fun S T hST => ?_, hone,
    fun B P₀ Pstar h => ?_⟩
  · unfold representedFraction; rw [div_le_one hn]; exact hcard S
  · unfold representedFraction
    apply div_le_div_of_nonneg_right _ hn.le
    have hsub : representedVoters I S ⊆ representedVoters I T := by
      intro i hi
      simp only [representedVoters, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      obtain ⟨p, hp⟩ := hi
      exact ⟨p, Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hp).1, hST (Finset.mem_inter.mp hp).2⟩⟩
    exact_mod_cast Finset.card_le_card hsub
  · obtain ⟨-, -, hcase⟩ := greedy_cc_outcome_feasible_exhaustive_or_covering I B P₀ Pstar h
    rcases hcase with hex | hcov
    · exact Or.inr hex
    · exact Or.inl ((hone Pstar).mpr hcov)
