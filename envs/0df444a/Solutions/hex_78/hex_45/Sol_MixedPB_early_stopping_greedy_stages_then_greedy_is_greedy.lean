-- Prove2me | solution 1 for MixedPB.early_stopping_greedy_stages_then_greedy_is_greedy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T23:36:42.193894+00:00
-- url     : https://prove2.me/submissions/5be34a49-a915-4ef7-9f56-9f3fb9f8a126

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB

namespace GChain

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma compose (I : Instance n P) (B₁ B₂ : ℝ) (hB : B₁ ≤ B₂) (S T U : Finset P)
    (h1 : GreedyRun I B₁ .earlyStopping S T) (h2 : GreedyRun I B₂ .standard T U) :
    GreedyRun I B₂ .standard S U := by
  induction h1 with
  | stop _ _ => exact h2
  | stop_early _ _ _ _ _ => exact h2
  | step_standard _ _ _ hv _ _ _ => cases hv
  | step_early S T p _ hmax haff _ ih =>
      exact GreedyRun.step_standard S U p rfl
        ⟨⟨hmax.1, haff.trans hB⟩, fun q hq => hmax.2 q hq.1⟩ (ih h2)

lemma run_length (I : Instance n P) (rs : List (VotingRule n P)) (bs : List ℝ) (S U : Finset P)
    (h : MixedRun I rs bs S U) : rs.length = bs.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ _ _ _ _ _ _ ih => simp [ih]

end GChain

open GChain in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (Rs : List (VotingRule n P))
    (hR : ∀ R ∈ Rs, ∀ B S, IsGreedyOutcome I .earlyStopping B S (R I B S))
    (G : VotingRule n P) (hG : ∀ B S, IsGreedyOutcome I .standard B S (G I B S))
    (bs : List ℝ) (B : ℝ) (hsched : (bs ++ [B]).Pairwise (· ≤ ·))
    (P₀ Pstar : Finset P) (h : MixedRun I (Rs ++ [G]) (bs ++ [B]) P₀ Pstar) :
    IsGreedyOutcome I .standard B P₀ Pstar := by
  unfold IsGreedyOutcome at *
  induction Rs generalizing bs P₀ with
  | nil =>
      cases bs with
      | nil =>
          cases h with
          | cons _ _ _ _ _ T _ hstep hrest =>
              cases hrest
              subst hstep
              exact hG B P₀
      | cons b bs' =>
          have := run_length I _ _ _ _ h
          simp at this
  | cons R Rs' ih =>
      cases bs with
      | nil =>
          have := run_length I _ _ _ _ h
          simp at this
      | cons b bs' =>
          cases h with
          | cons _ _ _ _ _ T _ hstep hrest =>
              rw [List.cons_append, List.pairwise_cons] at hsched
              have hbB : b ≤ B := hsched.1 B (by simp)
              have hT := ih (fun R' hR' => hR R' (by simp [hR'])) bs' hsched.2 T hrest
              subst hstep
              exact compose I b B hbB P₀ _ Pstar (hR R (by simp) b P₀) hT
