-- Prove2me | solution 1 for MixedPB.exists_greedy_early_stopping_outcome
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:26:09.097094+00:00
-- url     : https://prove2.me/submissions/c2a257a2-e3c5-4543-8dab-962f0e0b231d

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB
namespace GreedyESExist

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem exists_run (I : Instance n P) (B_G : ℝ) :
    ∀ k : ℕ, ∀ S : Finset P, (Finset.univ \ S).card = k →
      ∃ T, GreedyRun I B_G .earlyStopping S T := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk
  by_cases hall : (Finset.univ \ S).Nonempty
  · obtain ⟨p, hpU, hpmax⟩ :=
      Finset.exists_max_image (Finset.univ \ S) (fun q => (supporters I q).card) hall
    have hpS : p ∉ S := (Finset.mem_sdiff.1 hpU).2
    have hmax : MaxSupportUnselected I S p :=
      ⟨hpS, fun q hq => hpmax q (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hq⟩)⟩
    by_cases haff : costSet I S + I.cost p ≤ B_G
    · have hcard : (Finset.univ \ insert p S).card < k := by
        rw [← hk]
        apply Finset.card_lt_card
        refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
        · intro x hx
          simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
            not_or] at hx ⊢
          exact hx.2
        · intro heq
          rw [← heq] at hpU
          simp at hpU
      obtain ⟨T, hT⟩ := ih _ hcard (insert p S) rfl
      exact ⟨T, GreedyRun.step_early S T p rfl hmax haff hT⟩
    · exact ⟨S, GreedyRun.stop_early S p rfl hmax (lt_of_not_ge haff)⟩
  · refine ⟨S, GreedyRun.stop S fun p hp => ?_⟩
    exact absurd ⟨p, Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hp⟩⟩ hall

end GreedyESExist
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ : Finset P) :
    ∃ Pstar, IsGreedyOutcome I .earlyStopping B_G P₀ Pstar :=
  MixedPB.GreedyESExist.exists_run I B_G _ P₀ rfl
