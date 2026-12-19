-- Prove2me | solution 1 for MixedPB.mixed_run_split_at_stage
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:09:14.861993+00:00
-- url     : https://prove2.me/submissions/7de25629-d3fe-49f6-96f2-c2e8f8393315

import Definitions.hex_23.hex_77.Def_MixedPB_MixedRule

set_option autoImplicit false

open MixedPB

namespace MRSplit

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

end MRSplit

open MRSplit in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (rs₁ rs₂ : List (VotingRule n P)) (bs₁ bs₂ : List ℝ)
    (hlen : rs₁.length = bs₁.length) (P₀ Pstar : Finset P)
    (h : MixedRun I (rs₁ ++ rs₂) (bs₁ ++ bs₂) P₀ Pstar) :
    ∃ M, MixedRun I rs₁ bs₁ P₀ M ∧ MixedRun I rs₂ bs₂ M Pstar ∧
      ∀ M', MixedRun I rs₁ bs₁ P₀ M' → M' = M := by
  obtain ⟨M, h1, h2⟩ := run_split I rs₁ rs₂ bs₁ bs₂ hlen P₀ Pstar h
  exact ⟨M, h1, h2, fun M' h' => run_det I _ _ _ _ _ h' h1⟩
