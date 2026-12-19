-- Prove2me | solution 1 for MixedPB.bos_voter_spending_le_cost_satisfaction
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:42:59.56059+00:00
-- url     : https://prove2.me/submissions/c58c7386-7522-48c9-aa5d-35cae03d4026

import Definitions.hex_67.hex_e2.Def_MixedPB_BOS
import Theorems.hex_16.hex_90.Thm_MixedPB_bos_total_charge_between_alpha_cost_and_cost
set_option autoImplicit false
open MixedPB

namespace BOSVoterBudgetAux
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma cs_split (I : Instance n P) (i : Fin n) (S T : Finset P) (p : P) (hpT : p ∈ T)
    (hpS : p ∉ S) :
    costSatisfaction I i (T \ S)
      = costSatisfaction I i (T \ insert p S) + (if p ∈ I.approvals i then I.cost p else 0) := by
  unfold costSatisfaction costSet
  by_cases hp : p ∈ I.approvals i
  · rw [if_pos hp]
    have hset : (T \ S) ∩ I.approvals i = insert p ((T \ insert p S) ∩ I.approvals i) := by
      ext q
      simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
      constructor
      · rintro ⟨⟨hqT, hqS⟩, hqA⟩
        by_cases hqp : q = p
        · exact Or.inl hqp
        · exact Or.inr ⟨⟨hqT, fun h => h.elim hqp hqS⟩, hqA⟩
      · rintro (rfl | ⟨⟨hqT, hqS⟩, hqA⟩)
        · exact ⟨⟨hpT, hpS⟩, hp⟩
        · exact ⟨⟨hqT, fun h => hqS (Or.inr h)⟩, hqA⟩
    have hnot : p ∉ (T \ insert p S) ∩ I.approvals i := by
      simp
    rw [hset, Finset.sum_insert hnot]; ring
  · rw [if_neg hp, add_zero]
    congr 1
    ext q
    simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_insert]
    constructor
    · rintro ⟨⟨hqT, hqS⟩, hqA⟩
      refine ⟨⟨hqT, ?_⟩, hqA⟩
      rintro (rfl | h)
      · exact hp hqA
      · exact hqS h
    · rintro ⟨⟨hqT, hqS⟩, hqA⟩
      exact ⟨⟨hqT, fun h => hqS (Or.inr h)⟩, hqA⟩

/-- One BOS step: budgets stay nonnegative, never increase, and a voter's charge is at most
the cost of the bought project (and zero for non-supporters). -/
lemma step_bounds (I : Instance n P) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (p : P) (α ρ : ℝ)
    (hbos : BOSAffordable I b p α ρ) (i : Fin n) :
    0 ≤ bosUpdate I b p ρ i ∧ bosUpdate I b p ρ i ≤ b i ∧
      b i ≤ bosUpdate I b p ρ i + (if p ∈ I.approvals i then I.cost p else 0) := by
  obtain ⟨hα0, hα1, hρ, haff⟩ := hbos
  have hc := (I.cost_pos p).le
  unfold bosUpdate
  by_cases hi : i ∈ supporters I p
  · have hp : p ∈ I.approvals i := by
      unfold supporters at hi; rw [Finset.mem_filter] at hi; exact hi.2
    rw [if_pos hi, if_pos hp]
    have htot := (bos_total_charge_between_alpha_cost_and_cost I b hb p α ρ hα0 hα1 hρ haff).2
    have hnn : ∀ j ∈ supporters I p, 0 ≤ b j - max 0 (b j - ρ * I.cost p) := by
      intro j _
      rcases le_total 0 (b j - ρ * I.cost p) with h | h
      · rw [max_eq_right h]; nlinarith
      · rw [max_eq_left h]; linarith [hb j]
    have hone : b i - max 0 (b i - ρ * I.cost p) ≤ I.cost p :=
      le_trans (Finset.single_le_sum (f := fun j => b j - max 0 (b j - ρ * I.cost p)) hnn hi) htot
    refine ⟨le_max_left _ _, ?_, by linarith⟩
    exact max_le (hb i) (by nlinarith)
  · rw [if_neg hi]
    refine ⟨hb i, le_rfl, ?_⟩
    split_ifs <;> linarith

lemma main (I : Instance n P) (B : ℝ) (b : Fin n → ℝ) (S : Finset P) (bf : Fin n → ℝ)
    (T : Finset P) (h : BOSRun I B b S bf T) :
    (∀ i, 0 ≤ b i) →
    S ⊆ T ∧ ∀ i, 0 ≤ bf i ∧ bf i ≤ b i ∧ b i ≤ bf i + costSatisfaction I i (T \ S) := by
  induction h with
  | stop b S hstop =>
    intro hb
    refine ⟨subset_rfl, fun i => ⟨hb i, le_rfl, ?_⟩⟩
    have : costSatisfaction I i (S \ S) = 0 := by
      simp [costSatisfaction, costSet]
    rw [this, add_zero]
  | step b S bf T p α ρ haff hbos hmin hrest ih =>
    intro hb
    have hstep := step_bounds I b hb p α ρ hbos
    obtain ⟨hsub, hld⟩ := ih (fun i => (hstep i).1)
    have hpT : p ∈ T := hsub (Finset.mem_insert_self p S)
    refine ⟨fun x hx => hsub (Finset.mem_insert_of_mem hx), fun i => ?_⟩
    obtain ⟨h0, h1, h2⟩ := hld i
    obtain ⟨_, h3, h4⟩ := hstep i
    rw [cs_split I i S T p hpT haff.1]
    exact ⟨h0, le_trans h1 h3, by linarith⟩

end BOSVoterBudgetAux

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (B : ℝ) (b : Fin n → ℝ) (hb : ∀ i, 0 ≤ b i) (S : Finset P)
    (bf : Fin n → ℝ) (T : Finset P) (h : BOSRun I B b S bf T) (i : Fin n) :
    0 ≤ bf i ∧ bf i ≤ b i ∧ b i - bf i ≤ costSatisfaction I i (T \ S) := by
  obtain ⟨h0, h1, h2⟩ := (BOSVoterBudgetAux.main I B b S bf T h hb).2 i
  exact ⟨h0, h1, by linarith⟩
