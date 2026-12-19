-- Prove2me | solution 1 for MixedPB.mixed_rule_with_exhaustive_completion_is_exhaustive
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:11:06.379716+00:00
-- url     : https://prove2.me/submissions/88c1bc74-b106-40eb-98b8-940cba8e4562

import Theorems.hex_4c.hex_90.Thm_MixedPB_mixed_stage_nested

set_option autoImplicit false

open MixedPB

namespace ComplEx

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma run_length (I : Instance n P) (rs : List (VotingRule n P)) (bs : List ℝ) (S U : Finset P)
    (h : MixedRun I rs bs S U) : rs.length = bs.length := by
  induction h with
  | nil _ => rfl
  | cons _ _ _ _ _ _ _ _ _ ih => simp [ih]

lemma run_det (I : Instance n P) (rs : List (VotingRule n P)) (bs : List ℝ) (S U U' : Finset P)
    (h : MixedRun I rs bs S U) (h' : MixedRun I rs bs S U') : U = U' := by
  induction h generalizing U' with
  | nil _ => cases h'; rfl
  | cons R B rs bs S T U hstep hrest ih =>
      cases h' with
      | cons _ _ _ _ _ T' _ hstep' hrest' =>
          subst hstep; subst hstep'; exact ih U' hrest'

lemma run_split (I : Instance n P) (rs₁ rs₂ : List (VotingRule n P)) (bs₁ bs₂ : List ℝ)
    (hlen : rs₁.length = bs₁.length) (S U : Finset P)
    (h : MixedRun I (rs₁ ++ rs₂) (bs₁ ++ bs₂) S U) :
    ∃ M, MixedRun I rs₁ bs₁ S M ∧ MixedRun I rs₂ bs₂ M U := by
  induction rs₁ generalizing bs₁ S with
  | nil =>
      cases bs₁ with
      | nil => exact ⟨S, MixedRun.nil S, by simpa using h⟩
      | cons _ _ => simp at hlen
  | cons R rs ih =>
      cases bs₁ with
      | nil => simp at hlen
      | cons b bs =>
          simp only [List.cons_append] at h
          cases h with
          | cons _ _ _ _ _ T _ hstep hrest =>
              obtain ⟨M, h1, h2⟩ := ih bs (by simpa using hlen) T hrest
              exact ⟨M, MixedRun.cons R b rs bs S T M hstep h1, h2⟩

end ComplEx

open ComplEx in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rs : List (VotingRule n P)) (R : VotingRule n P)
    (bs : List ℝ) (B : ℝ) (P₀ Pstar : Finset P) (hR : IsExhaustiveRule R)
    (hexec : IsMixedExecution I (rs ++ [R]) (bs ++ [B]) P₀ Pstar) :
    ExhaustiveAt I B Pstar := by
  have hlen1 := run_length I _ _ _ _ hexec.2.2.2.2
  have hlen : rs.length = bs.length := by simpa using hlen1
  obtain ⟨M, h1, h2⟩ := run_split I rs [R] bs [B] hlen P₀ Pstar hexec.2.2.2.2
  have hpost : Pstar = R I B M := by
    cases h2 with
    | cons _ _ _ _ _ T _ hstep hrest => cases hrest; exact hstep
  have hs : HasStage I (rs ++ [R]) (bs ++ [B]) P₀ Pstar R B M Pstar :=
    ⟨rs, [], bs, [], rfl, rfl, h1, hpost, MixedRun.nil _⟩
  have hcost : costSet I M ≤ B := (mixed_stage_nested I _ _ _ _ _ _ _ _ hexec hs).2.2.2.1
  have hB := hexec.2.1.2.1 B (by simp)
  rw [hpost]
  exact hR.2 I B M ⟨hB.1, hB.2, hcost⟩
