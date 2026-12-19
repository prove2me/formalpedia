-- Prove2me | solution 1 for MixedPB.trivial_adaptation_voting_rule
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:19:01.488756+00:00
-- url     : https://prove2.me/submissions/f5c02fb6-9658-4707-ad7b-6cc5e76ae3df

import Definitions.hex_b5.hex_ff.Def_MixedPB_VotingRule

set_option autoImplicit false

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (R : VotingRule n P)
    (hR : ∀ (I : Instance n P) (B : ℝ), 0 ≤ B → costSet I (R I B ∅) ≤ B) :
    IsVotingRule (fun I B P₀ => P₀ ∪ R I (B - costSet I P₀) ∅) ∧
    ∀ (I : Instance n P) (B : ℝ) (P₀ : Finset P),
      costSet I (P₀ ∪ R I (B - costSet I P₀) ∅) =
        costSet I P₀ + costSet I (R I (B - costSet I P₀) ∅) -
          costSet I (P₀ ∩ R I (B - costSet I P₀) ∅) := by
  classical
  have hsplit : ∀ (I : Instance n P) (A C : Finset P),
      costSet I (A ∪ C) = costSet I A + costSet I C - costSet I (A ∩ C) := by
    intro I A C
    have : costSet I (A ∪ C) + costSet I (A ∩ C) = costSet I A + costSet I C := by
      unfold costSet; exact Finset.sum_union_inter
    linarith
  refine ⟨?_, fun I B P₀ => hsplit I _ _⟩
  intro I B P₀ ⟨_, _, hc⟩
  refine ⟨Finset.subset_union_left, ?_⟩
  have h1 := hR I (B - costSet I P₀) (by linarith)
  have h3 : 0 ≤ costSet I (P₀ ∩ R I (B - costSet I P₀) ∅) :=
    Finset.sum_nonneg fun p _ => (I.cost_pos p).le
  rw [hsplit]
  linarith
