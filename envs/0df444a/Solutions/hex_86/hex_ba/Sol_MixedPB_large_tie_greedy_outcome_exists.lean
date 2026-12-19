-- Prove2me | solution 1 for MixedPB.large_tie_greedy_outcome_exists
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:24:29.976333+00:00
-- url     : https://prove2.me/submissions/249974f6-aa01-4b15-b07f-c31ac74dbde4

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy

set_option autoImplicit false

namespace MixedPB
namespace GreedyLargeExist

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

theorem exists_run (I : Instance n P) (B_G : ℝ) :
    ∀ k : ℕ, ∀ S : Finset P, (Finset.univ \ S).card = k →
      ∃ T, LargeTieGreedyRun I B_G S T := by
  classical
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro S hk
  by_cases hex : ExhaustiveAt I B_G S
  · exact ⟨S, LargeTieGreedyRun.stop S hex⟩
  · unfold ExhaustiveAt at hex
    push Not at hex
    set Aff := Finset.univ.filter (fun q => AffordableAt I B_G S q) with hAff
    have hne : Aff.Nonempty := by
      obtain ⟨q, hq, hc⟩ := hex
      exact ⟨q, Finset.mem_filter.2 ⟨Finset.mem_univ _, hq, hc⟩⟩
    obtain ⟨p₁, hp₁A, hp₁max⟩ :=
      Finset.exists_max_image Aff (fun q => (supporters I q).card) hne
    set Top := Aff.filter (fun q => (supporters I q).card = (supporters I p₁).card) with hTop
    have hne' : Top.Nonempty := ⟨p₁, Finset.mem_filter.2 ⟨hp₁A, rfl⟩⟩
    obtain ⟨p, hpT, hpcost⟩ := Finset.exists_max_image Top I.cost hne'
    have hpA : p ∈ Aff := (Finset.mem_filter.1 hpT).1
    have hpsup : (supporters I p).card = (supporters I p₁).card := (Finset.mem_filter.1 hpT).2
    have hpaff : AffordableAt I B_G S p := (Finset.mem_filter.1 hpA).2
    have hmax : MaxSupportAffordable I B_G S p :=
      ⟨hpaff, fun q hq => hpsup ▸ hp₁max q (Finset.mem_filter.2 ⟨Finset.mem_univ _, hq⟩)⟩
    have hlarge : LargeProjectTie I B_G S p := by
      refine ⟨hmax, fun q hq => hpcost q ?_⟩
      have hqA : q ∈ Aff := Finset.mem_filter.2 ⟨Finset.mem_univ _, hq.1⟩
      refine Finset.mem_filter.2 ⟨hqA, ?_⟩
      exact le_antisymm (hp₁max q hqA) (hpsup ▸ hq.2 p hpaff)
    have hcard : (Finset.univ \ insert p S).card < k := by
      rw [← hk]
      apply Finset.card_lt_card
      refine Finset.ssubset_iff_subset_ne.2 ⟨?_, ?_⟩
      · intro x hx
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          not_or] at hx ⊢
        exact hx.2
      · intro heq
        have hp1 : p ∈ Finset.univ \ S := by simp [hpaff.1]
        rw [← heq] at hp1
        simp at hp1
    obtain ⟨T, hT⟩ := ih _ hcard (insert p S) rfl
    exact ⟨T, LargeTieGreedyRun.step S T p hlarge hT⟩

theorem large_run_is_run (I : Instance n P) (B_G : ℝ) {S T : Finset P}
    (h : LargeTieGreedyRun I B_G S T) : GreedyRun I B_G .standard S T := by
  induction h with
  | stop S hstop => exact GreedyRun.stop S hstop
  | step S T p hlarge _ ih => exact GreedyRun.step_standard S T p rfl hlarge.1 ih

end GreedyLargeExist
end MixedPB

open MixedPB in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B_G : ℝ) (P₀ : Finset P) :
    (∃ Pstar, IsLargeTieGreedyOutcome I B_G P₀ Pstar) ∧
    ∀ Pstar, IsLargeTieGreedyOutcome I B_G P₀ Pstar → IsGreedyOutcome I .standard B_G P₀ Pstar :=
  ⟨MixedPB.GreedyLargeExist.exists_run I B_G _ P₀ rfl,
    fun _ h => MixedPB.GreedyLargeExist.large_run_is_run I B_G h⟩
