-- Prove2me | solution 1 for MixedPB.appendix_c_voter_threshold_bounds
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:20:59.555389+00:00
-- url     : https://prove2.me/submissions/2fdb7ee2-e75b-4518-96ae-f135ca5f2d9a

import Theorems.hex_0f.hex_d5.Thm_MixedPB_min_share_mono_of_payments_le
import Definitions.hex_3e.hex_00.Def_MixedPB_ValueBased
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit

set_option autoImplicit false

namespace MixedPB.VoterThrLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma value_pos (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (p : P) :
    0 < projectValue I μ p := by
  unfold projectValue
  have h1 : (0 : ℝ) < (supporters I p).card := by
    exact_mod_cast Finset.card_pos.2 (I.support_nonempty p)
  exact div_pos (mul_pos h1 (hμ p)) (I.cost_pos p)

lemma vstar_nonneg (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ)
    (B_MES : ℝ) (P₀ : Finset P) (vstar : ℝ) (hv : IsThresholdValue I μ B_MES P₀ vstar) :
    0 ≤ vstar := by
  rcases hv with ⟨-, rfl⟩ | ⟨⟨p, -, rfl⟩, -⟩
  · exact le_rfl
  · exact (value_pos I μ hμ p).le

end MixedPB.VoterThrLemma

open MixedPB MixedPB.VoterThrLemma in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (μ : P → ℝ) (hμ : PositiveSatisfaction I μ) (B_MES : ℝ)
    (P₀ : Finset P) (vstar : ℝ) (hv : IsThresholdValue I μ B_MES P₀ vstar)
    (vi : Fin n → ℝ)
    (hvi : ∀ i, ((¬ ∃ p ∈ I.approvals i, ThresholdEligible I μ B_MES P₀ p) ∧ vi i = 0) ∨
      ((∃ p ∈ I.approvals i, ThresholdEligible I μ B_MES P₀ p ∧ projectValue I μ p = vi i) ∧
        ∀ q ∈ I.approvals i, ThresholdEligible I μ B_MES P₀ q → projectValue I μ q ≤ vi i))
    (α : ℝ) (b b' bE : Fin n → ℝ) (αV αV' αE : ℝ)
    (hb : IsRebalanced I α (valueBasedPayment I μ P₀ vstar) b)
    (hb' : IsRebalanced I α
      (fun i => ∑ p ∈ P₀ ∩ I.approvals i, μ p / max (projectValue I μ p) (vi i)) b')
    (hbE : IsRebalanced I α (equalSplitPayment I P₀) bE)
    (h1 : IsMinimumVoterBudgetShare I (valueBasedPayment I μ P₀ vstar) b αV)
    (h2 : IsMinimumVoterBudgetShare I
      (fun i => ∑ p ∈ P₀ ∩ I.approvals i, μ p / max (projectValue I μ p) (vi i)) b' αV')
    (h3 : IsMinimumVoterBudgetShare I (equalSplitPayment I P₀) bE αE) :
    (∀ i, vi i ≤ vstar) ∧ αV ≤ αV' ∧ αV' ≤ αE := by
  have hle : ∀ i, vi i ≤ vstar := by
    intro i
    rcases hvi i with ⟨-, h0⟩ | ⟨⟨p, -, hp, hpv⟩, -⟩
    · rw [h0]; exact vstar_nonneg I μ hμ B_MES P₀ vstar hv
    · rw [← hpv]
      rcases hv with ⟨hne, -⟩ | ⟨-, hmax⟩
      · exact absurd ⟨p, hp⟩ hne
      · exact hmax p hp
  refine ⟨hle, ?_, ?_⟩
  · refine min_share_mono_of_payments_le I α _ _ b b' (fun i => ?_) hb hb' I.budget_pos
      αV αV' h1 h2
    unfold valueBasedPayment
    refine Finset.sum_le_sum fun p _ => ?_
    have hvp := value_pos I μ hμ p
    exact div_le_div_of_nonneg_left (hμ p).le (lt_max_of_lt_left hvp)
      (max_le_max le_rfl (hle i))
  · refine min_share_mono_of_payments_le I α _ _ b' bE (fun i => ?_) hb' hbE I.budget_pos
      αV' αE h2 h3
    unfold equalSplitPayment
    refine Finset.sum_le_sum fun p _ => ?_
    have hvp := value_pos I μ hμ p
    have hN : (0 : ℝ) < (supporters I p).card := by
      exact_mod_cast Finset.card_pos.2 (I.support_nonempty p)
    calc μ p / max (projectValue I μ p) (vi i) ≤ μ p / projectValue I μ p :=
          div_le_div_of_nonneg_left (hμ p).le hvp (le_max_left _ _)
      _ = I.cost p / (supporters I p).card := by
          unfold projectValue
          field_simp [(hμ p).ne', (I.cost_pos p).ne', hN.ne']
