-- Prove2me | solution 1 for MixedPB.greedy_share_can_improve_seq_phragmen_proportionality
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T02:11:31.93607+00:00
-- url     : https://prove2.me/submissions/66260502-b79d-41ea-8145-34138d44122d

import Theorems.hex_5a.hex_fe.Thm_MixedPB_exists_seq_phragmen_outcome
import Definitions.hex_b4.hex_2f.Def_MixedPB_EJRPlus
import Definitions.hex_51.hex_4f.Def_MixedPB_Greedy
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
set_option autoImplicit false
open MixedPB

namespace PhragMixAux

noncomputable def I0 : Instance 2 (Fin 3) where
  budget := 8
  approvals := fun i => if i = 0 then {0, 2} else {1, 2}
  cost := ![1, 2, 6]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> norm_num
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

lemma supp0 : supporters I0 0 = {0} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp1 : supporters I0 1 = {1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp2 : supporters I0 2 = {0, 1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]

lemma c0 : I0.cost 0 = 1 := rfl
lemma c1 : I0.cost 1 = 2 := rfl
lemma c2 : I0.cost 2 = 6 := rfl
lemma hB : I0.budget = 8 := rfl

lemma eA (ℓ : Fin 2 → ℝ) (s : ℝ) : phragmenEarned I0 ℓ 0 s = max 0 (s - ℓ 0) := by
  unfold phragmenEarned; rw [supp0, Finset.sum_singleton]
lemma eB (ℓ : Fin 2 → ℝ) (s : ℝ) : phragmenEarned I0 ℓ 1 s = max 0 (s - ℓ 1) := by
  unfold phragmenEarned; rw [supp1, Finset.sum_singleton]
lemma eC (ℓ : Fin 2 → ℝ) (s : ℝ) :
    phragmenEarned I0 ℓ 2 s = max 0 (s - ℓ 0) + max 0 (s - ℓ 1) := by
  unfold phragmenEarned; rw [supp2, Finset.sum_pair (by decide)]

lemma cost_empty : costSet I0 ∅ = 0 := by simp [costSet]
lemma cost_a : costSet I0 {0} = 1 := by unfold costSet; rw [Finset.sum_singleton, c0]
lemma cost_ab : costSet I0 {0, 1} = 3 := by
  unfold costSet; rw [Finset.sum_pair (by decide), c0, c1]; norm_num

lemma stop_only (ℓ : Fin 2 → ℝ) (S : Finset (Fin 3)) (ℓf : Fin 2 → ℝ) (T : Finset (Fin 3))
    (h : SeqPhragmenRun I0 I0.budget ℓ S ℓf T) (hno : ∀ q, ¬ AffordableAt I0 I0.budget S q) :
    T = S := by
  cases h with
  | stop _ _ _ => rfl
  | step _ _ _ _ p t haff _ _ _ => exact absurd haff (hno p)

lemma no_aff_ab : ∀ q, ¬ AffordableAt I0 I0.budget {0, 1} q := by
  intro q ⟨hq, hle⟩
  rw [cost_ab, hB] at hle
  fin_cases q
  · simp at hq
  · simp at hq
  · norm_num [I0] at hle

lemma max_le' (a b : ℝ) (h : a ≤ b) (hb : 0 ≤ b) : max 0 a ≤ b := max_le hb h

lemma run_from_a (ℓ : Fin 2 → ℝ) (h0 : ℓ 0 = 1) (h1 : ℓ 1 = 0) (ℓf : Fin 2 → ℝ)
    (T : Finset (Fin 3)) (h : SeqPhragmenRun I0 I0.budget ℓ {0} ℓf T) : T = {0, 1} := by
  generalize hS : ({0} : Finset (Fin 3)) = S at h
  cases h with
  | stop _ _ hstop =>
    exfalso; subst hS
    rcases hstop with hex | hnone
    · have := hex 1 (by simp); rw [cost_a, c1, hB] at this; norm_num at this
    · have := hnone 1 ⟨by simp, by rw [cost_a, c1, hB]; norm_num⟩
      rw [supp1] at this; simp at this
  | step _ _ _ _ p t haff ht hmin hrest =>
    subst hS
    have hp : p = 1 ∨ p = 2 := by
      obtain ⟨hp, _⟩ := haff
      fin_cases p
      · simp at hp
      · left; rfl
      · right; rfl
    rcases hp with rfl | rfl
    · have : insert (1 : Fin 3) ({0} : Finset (Fin 3)) = {0, 1} := by decide
      rw [this] at hrest
      exact stop_only _ _ _ _ hrest no_aff_ab
    · exfalso
      rw [eC, c2, h0, h1] at ht
      have ht2 : 2 < t := by
        by_contra hle; rw [not_lt] at hle
        have e1 : max 0 (t - 1) ≤ 1 := max_le' _ _ (by linarith) (by norm_num)
        have e2 : max 0 (t - 0) ≤ 2 := max_le' _ _ (by linarith) (by norm_num)
        linarith
      have := hmin 1 ⟨by simp, by rw [cost_a, c1, hB]; norm_num⟩ 2 ht2
      rw [eB, c1, h1] at this
      norm_num at this

lemma run_from_empty (ℓf : Fin 2 → ℝ) (T : Finset (Fin 3))
    (h : SeqPhragmenRun I0 I0.budget (fun _ => 0) ∅ ℓf T) : T = {0, 1} := by
  generalize hS : (∅ : Finset (Fin 3)) = S at h
  generalize hL : (fun _ => (0 : ℝ)) = L at h
  cases h with
  | stop _ _ hstop =>
    exfalso; subst hS
    rcases hstop with hex | hnone
    · have := hex 0 (by simp); rw [cost_empty, c0, hB] at this; norm_num at this
    · have := hnone 0 ⟨by simp, by rw [cost_empty, c0, hB]; norm_num⟩
      rw [supp0] at this; simp at this
  | step _ _ _ _ p t haff ht hmin hrest =>
    subst hS; subst hL
    have haffA : AffordableAt I0 I0.budget ∅ 0 := ⟨by simp, by rw [cost_empty, c0, hB]; norm_num⟩
    have hp : p = 0 ∨ p = 1 ∨ p = 2 := by fin_cases p <;> simp
    rcases hp with rfl | rfl | rfl
    · have ht1 : t = 1 := by
        rw [eA, c0] at ht
        rcases le_total 0 (t - 0) with h0 | h0
        · rw [max_eq_right h0] at ht; linarith
        · rw [max_eq_left h0] at ht; norm_num at ht
      subst ht1
      have : insert (0 : Fin 3) (∅ : Finset (Fin 3)) = {0} := by decide
      rw [this] at hrest
      refine run_from_a _ ?_ ?_ _ _ hrest
      · simp [phragmenUpdate, supp0]
      · simp [phragmenUpdate, supp0]
    · exfalso
      rw [eB, c1] at ht
      have ht1 : 1 < t := by
        by_contra hle; rw [not_lt] at hle
        have : max 0 (t - 0) ≤ 1 := max_le' _ _ (by linarith) (by norm_num)
        linarith
      have := hmin 0 haffA 1 ht1
      rw [eA, c0] at this; norm_num at this
    · exfalso
      rw [eC, c2] at ht
      have ht1 : 1 < t := by
        by_contra hle; rw [not_lt] at hle
        have e1 : max 0 (t - 0) ≤ 1 := max_le' _ _ (by linarith) (by norm_num)
        linarith
      have := hmin 0 haffA 1 ht1
      rw [eA, c0] at this; norm_num at this


lemma supp_card (q : Fin 3) : (supporters I0 q).card ≤ 2 := by
  have := Finset.card_le_univ (supporters I0 q); simpa using this

lemma greedy_unique (T : Finset (Fin 3))
    (h : GreedyRun I0 (3 / 4 * I0.budget) .standard ∅ T) : T = {2} := by
  generalize hS : (∅ : Finset (Fin 3)) = S at h
  cases h with
  | stop _ hstop =>
    subst hS
    have := hstop 0 (by simp); rw [cost_empty, c0, hB] at this; norm_num at this
  | stop_early _ _ hv _ _ => cases hv
  | step_early _ _ _ hv _ _ _ => cases hv
  | step_standard _ _ p _ hmax hrest =>
    subst hS
    have hp : p = 2 := by
      obtain ⟨_, hsup⟩ := hmax
      have h2 := hsup 2 ⟨by simp, by rw [cost_empty, c2, hB]; norm_num⟩
      rw [supp2] at h2
      rcases (show p = 0 ∨ p = 1 ∨ p = 2 by fin_cases p <;> simp) with rfl | rfl | rfl
      · rw [supp0] at h2; simp at h2
      · rw [supp1] at h2; simp at h2
      · rfl
    subst hp
    have : insert (2 : Fin 3) (∅ : Finset (Fin 3)) = {2} := by decide
    rw [this] at hrest
    cases hrest with
    | stop _ _ => rfl
    | stop_early _ _ hv _ _ => cases hv
    | step_early _ _ _ hv _ _ _ => cases hv
    | step_standard _ _ q _ hmax' _ =>
      exfalso
      obtain ⟨⟨hq, hle⟩, _⟩ := hmax'
      have hc : costSet I0 {2} = 6 := by unfold costSet; rw [Finset.sum_singleton, c2]
      rw [hc, hB] at hle
      fin_cases q
      · norm_num [I0] at hle
      · norm_num [I0] at hle
      · simp at hq

lemma greedy_exists : GreedyRun I0 (3 / 4 * I0.budget) .standard ∅ {2} := by
  have hc : costSet I0 {2} = 6 := by unfold costSet; rw [Finset.sum_singleton, c2]
  have hrest : GreedyRun I0 (3 / 4 * I0.budget) .standard {2} {2} := by
    refine GreedyRun.stop _ ?_
    intro q hq
    rw [hc, hB]
    fin_cases q
    · norm_num [I0]
    · norm_num [I0]
    · simp at hq
  have : insert (2 : Fin 3) (∅ : Finset (Fin 3)) = {2} := by decide
  refine GreedyRun.step_standard ∅ {2} 2 rfl ⟨⟨by simp, ?_⟩, fun q _ => ?_⟩ (this ▸ hrest)
  · rw [cost_empty, c2, hB]; norm_num
  · rw [supp2]; simpa using supp_card q

lemma es_eq (i : Fin 2) : equalSplitPayment I0 {2} i = 3 := by
  unfold equalSplitPayment
  have : ({2} : Finset (Fin 3)) ∩ I0.approvals i = {2} := by
    ext q; fin_cases i <;> fin_cases q <;> simp [I0]
  rw [this, Finset.sum_singleton, supp2, c2]
  norm_num

lemma cost_c : costSet I0 {2} = 6 := by unfold costSet; rw [Finset.sum_singleton, c2]
lemma cost_ac : costSet I0 {0, 2} = 7 := by
  unfold costSet; rw [Finset.sum_pair (by decide), c0, c2]; norm_num

lemma no_aff_ac : ∀ q, ¬ AffordableAt I0 I0.budget {0, 2} q := by
  intro q ⟨hq, hle⟩
  rw [cost_ac, hB] at hle
  fin_cases q
  · simp at hq
  · norm_num [I0] at hle
  · simp at hq

lemma phrag_from_c (ℓf : Fin 2 → ℝ) (T : Finset (Fin 3))
    (h : SeqPhragmenRun I0 I0.budget (equalSplitPayment I0 {2}) {2} ℓf T) : T = {0, 2} := by
  generalize hS : ({2} : Finset (Fin 3)) = S at h
  generalize hL : equalSplitPayment I0 {2} = L at h
  have haffA : AffordableAt I0 I0.budget {2} 0 := ⟨by simp, by rw [cost_c, c0, hB]; norm_num⟩
  cases h with
  | stop _ _ hstop =>
    exfalso; subst hS
    rcases hstop with hex | hnone
    · have := hex 0 (by simp); rw [cost_c, c0, hB] at this; norm_num at this
    · have := hnone 0 haffA; rw [supp0] at this; simp at this
  | step _ _ _ _ p t haff ht hmin hrest =>
    subst hS; subst hL
    have hp : p = 0 ∨ p = 1 := by
      obtain ⟨hp, _⟩ := haff
      fin_cases p
      · left; rfl
      · right; rfl
      · simp at hp
    rcases hp with rfl | rfl
    · have : insert (0 : Fin 3) ({2} : Finset (Fin 3)) = {0, 2} := by decide
      rw [this] at hrest
      exact stop_only _ _ _ _ hrest no_aff_ac
    · exfalso
      rw [eB, c1, es_eq] at ht
      have ht4 : 4 < t := by
        by_contra hle; rw [not_lt] at hle
        have : max 0 (t - 3) ≤ 1 := max_le' _ _ (by linarith) (by norm_num)
        linarith
      have := hmin 0 haffA 4 ht4
      rw [eA, c0, es_eq] at this; norm_num at this

lemma ejr_ac : EJRPlus I0 1 {0, 2} := by
  intro N' hne p hp
  rw [Finset.mem_sdiff] at hp
  obtain ⟨hpc, hpn⟩ := hp
  have hall := (Finset.mem_filter.mp hpc).2
  have hp1 : p = 1 := by
    fin_cases p
    · simp at hpn
    · rfl
    · simp at hpn
  subst hp1
  have hsub : N' ⊆ {1} := by
    intro i hi
    have := hall i hi
    fin_cases i
    · simp [I0] at this
    · simp
  have hcard : (N'.card : ℝ) ≤ 1 := by exact_mod_cast (Finset.card_le_card hsub).trans (by simp)
  obtain ⟨i, hi⟩ := hne
  have hi1 : i = 1 := Finset.mem_singleton.mp (hsub hi)
  subst hi1
  refine ⟨1, hi, ?_⟩
  have hs1 : costSatisfaction I0 1 {0, 2} = 6 := by
    unfold costSatisfaction costSet
    have : ({0, 2} : Finset (Fin 3)) ∩ I0.approvals 1 = {2} := by
      ext q; fin_cases q <;> simp [I0]
    rw [this, Finset.sum_singleton, c2]
  rw [hs1, hB, c1]
  push_cast
  nlinarith

end PhragMixAux

open PhragMixAux in
theorem solution :
    ∃ (I : Instance 2 (Fin 3)), I.budget = 8 ∧
      (∀ Q, IsSeqPhragmenOutcome I I.budget (fun _ => 0) ∅ Q → ¬ EJRPlus I 1 Q) ∧
      (∃ T Q, IsGreedyOutcome I .standard (3 / 4 * I.budget) ∅ T ∧
        IsSeqPhragmenOutcome I I.budget (equalSplitPayment I T) T Q) ∧
      (∀ T Q, IsGreedyOutcome I .standard (3 / 4 * I.budget) ∅ T →
        IsSeqPhragmenOutcome I I.budget (equalSplitPayment I T) T Q → EJRPlus I 1 Q) := by
  refine ⟨I0, rfl, ?_, ?_, ?_⟩
  · rintro Q ⟨ℓf, h⟩ hejr
    have hQ := run_from_empty ℓf Q h
    subst hQ
    have hmem : (2 : Fin 3) ∈ commonApproved I0 Finset.univ \ {0, 1} := by
      rw [Finset.mem_sdiff]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i _ => ?_⟩, by decide⟩
      fin_cases i <;> simp [I0]
    obtain ⟨i, -, hi⟩ := hejr Finset.univ Finset.univ_nonempty 2 hmem
    rw [hB, c2] at hi
    have hs0 : costSatisfaction I0 0 {0, 1} = 1 := by
      unfold costSatisfaction costSet
      have : ({0, 1} : Finset (Fin 3)) ∩ I0.approvals 0 = {0} := by
        ext q; fin_cases q <;> simp [I0]
      rw [this, Finset.sum_singleton, c0]
    have hs1 : costSatisfaction I0 1 {0, 1} = 2 := by
      unfold costSatisfaction costSet
      have : ({0, 1} : Finset (Fin 3)) ∩ I0.approvals 1 = {1} := by
        ext q; fin_cases q <;> simp [I0]
      rw [this, Finset.sum_singleton, c1]
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue] at hi; rw [hs0] at hi; norm_num at hi
    · simp only [Fin.mk_one, Fin.isValue] at hi; rw [hs1] at hi; norm_num at hi
  · obtain ⟨Q, hQ, -⟩ := exists_seq_phragmen_outcome I0 I0.budget (equalSplitPayment I0 {2}) {2}
    exact ⟨{2}, Q, greedy_exists, hQ⟩
  · rintro T Q hT ⟨ℓf, h⟩
    have hT' := greedy_unique T hT
    subst hT'
    have hQ := phrag_from_c ℓf Q h
    subst hQ
    exact ejr_ac
