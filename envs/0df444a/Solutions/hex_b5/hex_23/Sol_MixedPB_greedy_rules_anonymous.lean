-- Prove2me | solution 1 for MixedPB.greedy_rules_anonymous
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T08:51:28.779012+00:00
-- url     : https://prove2.me/submissions/2e82fe32-d572-40be-ae3c-e0c24875df8b

import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
import Definitions.hex_8c.hex_d6.Def_MixedPB_ValueGreedy

set_option autoImplicit false

open MixedPB

namespace Anon

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma card_comp (τ : Fin n ≃ Fin n) (f : Fin n → Prop) [DecidablePred f] :
    (Finset.univ.filter fun i => f (τ i)).card = (Finset.univ.filter f).card := by
  rw [Finset.card_filter, Finset.card_filter]
  exact Equiv.sum_comp τ (fun j => if f j then 1 else 0)

section
variable (I I' : Instance n P) (τ : Fin n ≃ Fin n)
  (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
include happ hcost

lemma supp_card (p : P) : (supporters I' p).card = (supporters I p).card := by
  unfold supporters
  simp only [happ]
  exact card_comp τ (fun j => p ∈ I.approvals j)

lemma score (S : Finset P) (p : P) : greedyCCScore I' S p = greedyCCScore I S p := by
  unfold greedyCCScore supporters
  rw [hcost, Finset.filter_filter, Finset.filter_filter]
  simp only [happ]
  rw [card_comp τ (fun j => p ∈ I.approvals j ∧ I.approvals j ∩ S = ∅)]

lemma cs (S : Finset P) : costSet I' S = costSet I S := by
  unfold costSet; rw [hcost]

lemma aff (B : ℝ) (S : Finset P) (p : P) : AffordableAt I' B S p ↔ AffordableAt I B S p := by
  unfold AffordableAt; rw [cs I I' τ happ hcost, hcost]

lemma exh (B : ℝ) (S : Finset P) : ExhaustiveAt I' B S ↔ ExhaustiveAt I B S := by
  unfold ExhaustiveAt; rw [cs I I' τ happ hcost, hcost]

lemma greedy_fwd (B : ℝ) (v : GreedyVariant) (S T : Finset P) (h : GreedyRun I B v S T) :
    GreedyRun I' B v S T := by
  induction h with
  | stop S hstop => exact GreedyRun.stop S ((exh I I' τ happ hcost B S).2 hstop)
  | stop_early S p hv hmax hun =>
      refine GreedyRun.stop_early S p hv ?_ ?_
      · unfold MaxSupportUnselected at hmax ⊢
        simpa [supp_card I I' τ happ hcost] using hmax
      · rw [cs I I' τ happ hcost, hcost]; exact hun
  | step_standard S T p hv hmax _ ih =>
      refine GreedyRun.step_standard S T p hv ⟨(aff I I' τ happ hcost B S p).2 hmax.1,
        fun q hq => ?_⟩ ih
      rw [supp_card I I' τ happ hcost, supp_card I I' τ happ hcost]
      exact hmax.2 q ((aff I I' τ happ hcost B S q).1 hq)
  | step_early S T p hv hmax hle _ ih =>
      refine GreedyRun.step_early S T p hv ?_ ?_ ih
      · unfold MaxSupportUnselected at hmax ⊢
        simpa [supp_card I I' τ happ hcost] using hmax
      · rw [cs I I' τ happ hcost, hcost]; exact hle

lemma cc_fwd (B : ℝ) (S T : Finset P) (h : GreedyCCRun I B S T) : GreedyCCRun I' B S T := by
  induction h with
  | stop S hstop =>
      refine GreedyCCRun.stop S ?_
      rcases hstop with h | h
      · exact Or.inl ((exh I I' τ happ hcost B S).2 h)
      · right; intro i; rw [happ]; exact h (τ i)
  | step S T p hunrep haff hmax _ ih =>
      refine GreedyCCRun.step S T p ?_ ((aff I I' τ happ hcost B S p).2 haff)
        (fun q hq => ?_) ih
      · obtain ⟨i, hi⟩ := hunrep
        exact ⟨τ.symm i, by rw [happ, Equiv.apply_symm_apply]; exact hi⟩
      · rw [score I I' τ happ hcost, score I I' τ happ hcost]
        exact hmax q ((aff I I' τ happ hcost B S q).1 hq)

lemma pv (μ : P → ℝ) (p : P) : projectValue I' μ p = projectValue I μ p := by
  unfold projectValue; rw [supp_card I I' τ happ hcost, hcost]

lemma vg_fwd (μ : P → ℝ) (B : ℝ) (S T : Finset P) (h : ValueGreedyRun I μ B S T) :
    ValueGreedyRun I' μ B S T := by
  induction h with
  | stop S hstop => exact ValueGreedyRun.stop S ((exh I I' τ happ hcost B S).2 hstop)
  | step S T p haff hmax _ ih =>
      refine ValueGreedyRun.step S T p ((aff I I' τ happ hcost B S p).2 haff)
        (fun q hq => ?_) ih
      rw [pv I I' τ happ hcost, pv I I' τ happ hcost]
      exact hmax q ((aff I I' τ happ hcost B S q).1 hq)

end

end Anon

open Anon in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I I' : Instance n P) (τ : Fin n ≃ Fin n)
    (happ : ∀ i, I'.approvals i = I.approvals (τ i)) (hcost : I'.cost = I.cost)
    (B : ℝ) (P₀ T : Finset P) :
    (∀ v : GreedyVariant, IsGreedyOutcome I' v B P₀ T ↔ IsGreedyOutcome I v B P₀ T) ∧
    (IsGreedyCCOutcome I' B P₀ T ↔ IsGreedyCCOutcome I B P₀ T) ∧
    (∀ μ : P → ℝ, IsValueGreedyOutcome I' μ B P₀ T ↔ IsValueGreedyOutcome I μ B P₀ T) := by
  have happ' : ∀ i, I.approvals i = I'.approvals (τ.symm i) := by
    intro i; rw [happ, Equiv.apply_symm_apply]
  refine ⟨fun v => ⟨greedy_fwd I' I τ.symm happ' hcost.symm B v P₀ T,
      greedy_fwd I I' τ happ hcost B v P₀ T⟩,
    ⟨cc_fwd I' I τ.symm happ' hcost.symm B P₀ T, cc_fwd I I' τ happ hcost B P₀ T⟩,
    fun μ => ⟨vg_fwd I' I τ.symm happ' hcost.symm μ B P₀ T, vg_fwd I I' τ happ hcost μ B P₀ T⟩⟩
