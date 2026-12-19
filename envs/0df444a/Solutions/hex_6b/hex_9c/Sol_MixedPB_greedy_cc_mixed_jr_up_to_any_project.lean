-- Prove2me | solution 1 for MixedPB.greedy_cc_mixed_jr_up_to_any_project
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:13:23.790876+00:00
-- url     : https://prove2.me/submissions/b126f436-b6e3-4086-b9e8-9acd6e7962c9

import Definitions.hex_48.hex_1c.Def_MixedPB_GreedyCC
set_option autoImplicit false
open MixedPB

namespace GreedyCCMixJRAux
variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

/-- Voters with no approved project in `S`. -/
def unrep (I : Instance n P) (S : Finset P) : Finset (Fin n) :=
  Finset.univ.filter fun i => I.approvals i ∩ S = ∅

lemma mem_unrep (I : Instance n P) (S : Finset P) (i : Fin n) :
    i ∈ unrep I S ↔ I.approvals i ∩ S = ∅ := by simp [unrep]

lemma unrep_insert_card (I : Instance n P) (S : Finset P) (q : P) :
    ((unrep I (insert q S)).card : ℝ) + ((supporters I q).filter fun i => I.approvals i ∩ S = ∅).card
      = (unrep I S).card := by
  have hsplit : unrep I S = unrep I (insert q S) ∪ ((supporters I q).filter fun i => I.approvals i ∩ S = ∅) := by
    ext i
    simp only [mem_unrep, Finset.mem_union, Finset.mem_filter, supporters, Finset.mem_univ, true_and]
    constructor
    · intro h
      by_cases hq : q ∈ I.approvals i
      · exact Or.inr ⟨hq, h⟩
      · left
        rw [Finset.inter_insert_of_notMem hq]; exact h
    · rintro (h | ⟨_, h⟩)
      · exact Finset.subset_empty.mp (le_trans (Finset.inter_subset_inter_left
          (Finset.subset_insert q S)) (Finset.subset_empty.mpr h))
      · exact h
  have hdisj : Disjoint (unrep I (insert q S)) ((supporters I q).filter fun i => I.approvals i ∩ S = ∅) := by
    rw [Finset.disjoint_left]
    intro i h1 h2
    rw [mem_unrep] at h1
    have hq : q ∈ I.approvals i := by
      have := (Finset.mem_filter.mp h2).1
      unfold supporters at this; exact (Finset.mem_filter.mp this).2
    have : q ∈ I.approvals i ∩ insert q S := Finset.mem_inter.mpr ⟨hq, Finset.mem_insert_self _ _⟩
    rw [h1] at this; exact Finset.notMem_empty _ this
  rw [hsplit, Finset.card_union_of_disjoint hdisj]; push_cast; ring

lemma key (I : Instance n P) (B D : ℝ) (p : P) (N' : Finset (Fin n)) (hN' : N'.Nonempty)
    (hsub : N' ⊆ supporters I p) (hH : I.cost p * n ≤ N'.card * (B - D))
    (S T : Finset P) (h : GreedyCCRun I B S T) :
    AffordableAt I B S p → (∀ i ∈ N', I.approvals i ∩ T = ∅) →
      (N'.card : ℝ) * (costSet I S - D) ≤ I.cost p * (n - (unrep I S).card) → p ∉ T → False := by
  have hc := I.cost_pos p
  have hk : (0 : ℝ) < N'.card := by exact_mod_cast hN'.card_pos
  induction h with
  | stop S hstop =>
    intro hp hN _ _
    rcases hstop with hex | hall
    · have := hex p hp.1; linarith [hp.2]
    · obtain ⟨i, hi⟩ := hN'
      obtain ⟨x, hx⟩ := hall i
      rw [hN i hi] at hx; exact Finset.notMem_empty _ hx
  | step S T q _ haffq hmax hrest ih =>
    intro hp hN hinv hpT
    -- `N'` stays unrepresented along the way
    have hsubT : insert q S ⊆ T := by
      clear ih hmax haffq hN hinv hpT hp
      generalize hS' : insert q S = S' at hrest
      clear hS'
      induction hrest with
      | stop _ _ => exact subset_rfl
      | step S _ q' _ _ _ _ ih' => exact (Finset.subset_insert q' S).trans ih'
    have hNS : ∀ i ∈ N', I.approvals i ∩ S = ∅ := fun i hi =>
      Finset.subset_empty.mp ((Finset.inter_subset_inter_left
        ((Finset.subset_insert q S).trans hsubT)).trans (Finset.subset_empty.mpr (hN i hi)))
    have hqp : q ≠ p := by
      rintro rfl; exact hpT (hsubT (Finset.mem_insert_self _ _))
    -- score bound: `q` covers at least `k c(q) / c(p)` new voters
    have hscore := hmax p hp
    have hpscore : (N'.card : ℝ) / I.cost p ≤ greedyCCScore I S p := by
      unfold greedyCCScore
      apply div_le_div_of_nonneg_right _ hc.le
      exact_mod_cast Finset.card_le_card fun i hi =>
        Finset.mem_filter.mpr ⟨hsub hi, hNS i hi⟩
    have hcq := I.cost_pos q
    set newc : ℝ := (((supporters I q).filter fun i => I.approvals i ∩ S = ∅).card : ℝ) with hnew
    have hq' : (N'.card : ℝ) * I.cost q ≤ I.cost p * newc := by
      have h1 : (N'.card : ℝ) / I.cost p ≤ newc / I.cost q := le_trans hpscore hscore
      rw [div_le_div_iff₀ hc hcq] at h1; linarith
    have hcard := unrep_insert_card I S q
    have hcins : costSet I (insert q S) = costSet I S + I.cost q := by
      unfold costSet; rw [Finset.sum_insert haffq.1]; ring
    have hinv' : (N'.card : ℝ) * (costSet I (insert q S) - D)
        ≤ I.cost p * (n - (unrep I (insert q S)).card) := by
      rw [hcins]; nlinarith
    have hpS' : p ∉ insert q S := by
      rw [Finset.mem_insert, not_or]; exact ⟨fun h => hqp h.symm, hp.1⟩
    by_cases hp' : costSet I (insert q S) + I.cost p ≤ B
    · exact ih ⟨hpS', hp'⟩ hN hinv' hpT
    · push_neg at hp'
      -- at least `k` voters remain unrepresented
      have hU : (N'.card : ℝ) ≤ (unrep I (insert q S)).card := by
        exact_mod_cast Finset.card_le_card fun i hi =>
          (mem_unrep I _ i).mpr (Finset.subset_empty.mp ((Finset.inter_subset_inter_left hsubT).trans
            (Finset.subset_empty.mpr (hN i hi))))
      have h2 : (N'.card : ℝ) * (costSet I (insert q S) - D) ≤ I.cost p * (n - N'.card) := by
        nlinarith
      -- `k (c(S') + c(p)) ≤ c(p) n ≤ k B`
      nlinarith

lemma run_subset (I : Instance n P) (B : ℝ) (S T : Finset P) (h : GreedyCCRun I B S T) : S ⊆ T := by
  induction h with
  | stop _ _ => exact subset_rfl
  | step S _ q _ _ _ _ ih' => exact (Finset.subset_insert q S).trans ih'

end GreedyCCMixJRAux

theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (α : ℝ) (P₀ Q : Finset P)
    (hQ : IsGreedyCCOutcome I (costSet I P₀ + α * I.budget) P₀ Q) :
    ∀ N' : Finset (Fin n), N'.Nonempty → (∀ i ∈ N', I.approvals i ∩ Q = ∅) →
      ∀ p ∈ commonApproved I N' \ Q, α * (N'.card : ℝ) * I.budget / (n : ℝ) < I.cost p := by
  intro N' hN' hN p hp
  rw [Finset.mem_sdiff] at hp
  obtain ⟨hpc, hpQ⟩ := hp
  have hn : (0 : ℝ) < n := by exact_mod_cast I.n_pos
  have hc := I.cost_pos p
  by_contra hviol
  push_neg at hviol
  have hsub : N' ⊆ supporters I p := by
    intro i hi
    unfold supporters; rw [Finset.mem_filter]
    exact ⟨Finset.mem_univ _, (Finset.mem_filter.mp hpc).2 i hi⟩
  have hH : I.cost p * n ≤ N'.card * (costSet I P₀ + α * I.budget - costSet I P₀) := by
    rw [le_div_iff₀ hn] at hviol; linarith
  have hk : (N'.card : ℝ) ≤ n := by exact_mod_cast (by simpa using Finset.card_le_univ N')
  have hk0 : (0 : ℝ) < N'.card := by exact_mod_cast hN'.card_pos
  have hcB : I.cost p ≤ α * I.budget := by
    have h1 : I.cost p * n ≤ N'.card * (α * I.budget) := by linarith
    have h2 : 0 ≤ α * I.budget := by nlinarith
    have : I.cost p * n ≤ n * (α * I.budget) := by nlinarith
    nlinarith
  have hU : ((GreedyCCMixJRAux.unrep I P₀).card : ℝ) ≤ n := by
    exact_mod_cast (by simpa using Finset.card_le_univ (GreedyCCMixJRAux.unrep I P₀))
  have hpP0 : p ∉ P₀ := by
    obtain ⟨i, hi⟩ := hN'
    intro h
    have hsubQ : P₀ ⊆ Q := GreedyCCMixJRAux.run_subset I _ P₀ Q hQ
    have hpi : p ∈ I.approvals i := (Finset.mem_filter.mp hpc).2 i hi
    have : p ∈ I.approvals i ∩ Q := Finset.mem_inter.mpr ⟨hpi, hsubQ h⟩
    rw [hN i hi] at this; exact Finset.notMem_empty _ this
  exact GreedyCCMixJRAux.key I _ (costSet I P₀) p N' ⟨_, hN'.choose_spec⟩ hsub hH P₀ Q hQ
    ⟨hpP0, by linarith⟩ hN (by nlinarith) hpQ
