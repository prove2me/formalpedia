-- Prove2me | solution 1 for MixedPB.multiwinner_greedy_efficient
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T17:11:14.111623+00:00
-- url     : https://prove2.me/submissions/30347560-cc5f-4075-8572-f8cfa338e8ad

import Theorems.hex_0d.hex_57.Thm_MixedPB_multiwinner_greedy_variants_equivalent

set_option autoImplicit false

namespace MixedPB.MWEffLemma
open MixedPB

variable {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]

lemma welfare_eq (I : Instance n P) (S : Finset P) :
    welfare I S = ∑ p ∈ S, ((supporters I p).card : ℝ) * I.cost p := by
  unfold welfare costSatisfaction costSet
  simp_rw [← Finset.filter_mem_eq_inter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rfl

lemma costSet_eq_card (I : Instance n P) (hc : ∀ p, I.cost p = 1) (S : Finset P) :
    costSet I S = S.card := by
  simp [costSet, hc]

/-- Final-state invariant of an early-stopping run with unit costs. -/
lemma early_final (I : Instance n P) (hc : ∀ p, I.cost p = 1) (B_G : ℝ) (S T : Finset P)
    (h : GreedyRun I B_G .earlyStopping S T)
    (hS : ∀ p ∈ S, ∀ q, q ∉ S → (supporters I q).card ≤ (supporters I p).card) :
    (∀ p ∈ T, ∀ q, q ∉ T → (supporters I q).card ≤ (supporters I p).card) ∧
      ∀ Q : Finset P, FeasibleAt I B_G Q → Q.card ≤ T.card := by
  induction h with
  | stop S hstop =>
    refine ⟨hS, fun Q hQ => ?_⟩
    by_cases hall : ∃ q, q ∉ S
    · obtain ⟨q, hq⟩ := hall
      have h1 := hstop q hq
      unfold FeasibleAt at hQ
      rw [costSet_eq_card I hc, hc q] at h1
      rw [costSet_eq_card I hc] at hQ
      have : (Q.card : ℝ) < S.card + 1 := lt_of_le_of_lt hQ h1
      exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
    · push Not at hall
      exact Finset.card_le_card fun x _ => hall x
  | stop_early S p _ hmax hun =>
    refine ⟨hS, fun Q hQ => ?_⟩
    unfold FeasibleAt at hQ
    rw [costSet_eq_card I hc, hc p] at hun
    rw [costSet_eq_card I hc] at hQ
    have : (Q.card : ℝ) < S.card + 1 := lt_of_le_of_lt hQ hun
    exact_mod_cast Nat.lt_succ_iff.1 (by exact_mod_cast this)
  | step_standard S T p hv => exact absurd hv (by decide)
  | step_early S T p _ hmax _ _ ih =>
    apply ih
    intro x hx q hq
    have hqS : q ∉ S := fun h => hq (Finset.mem_insert_of_mem h)
    rcases Finset.mem_insert.1 hx with rfl | hxS
    · exact hmax.2 q hqS
    · exact hS x hxS q hqS

omit [Fintype P] in
/-- Exchange argument. -/
lemma exchange (w : P → ℝ) (hw : ∀ p, 0 ≤ w p) (T Q : Finset P)
    (hdom : ∀ p ∈ T, ∀ q, q ∉ T → w q ≤ w p) (hcard : Q.card ≤ T.card) :
    ∑ p ∈ Q, w p ≤ ∑ p ∈ T, w p := by
  have e1 := Finset.sum_sdiff (f := w) (Finset.inter_subset_left : Q ∩ T ⊆ Q)
  have e2 := Finset.sum_sdiff (f := w) (Finset.inter_subset_right : Q ∩ T ⊆ T)
  have hsd : Q \ (Q ∩ T) = Q \ T := by ext x; simp
  have htd : T \ (Q ∩ T) = T \ Q := by ext x; simp
  rw [hsd] at e1; rw [htd] at e2
  have hc : (Q \ T).card ≤ (T \ Q).card := by
    have a := Finset.card_sdiff_add_card_inter Q T
    have b := Finset.card_sdiff_add_card_inter T Q
    rw [Finset.inter_comm] at b; omega
  suffices ∑ p ∈ Q \ T, w p ≤ ∑ p ∈ T \ Q, w p by linarith
  rcases (T \ Q).eq_empty_or_nonempty with he | hne
  · rw [he, Finset.card_empty] at hc
    rw [Finset.card_eq_zero.1 (Nat.le_zero.1 hc), he]
  · set a := (T \ Q).inf' hne w
    have h1 : ∑ p ∈ Q \ T, w p ≤ (Q \ T).card • a := by
      apply Finset.sum_le_card_nsmul
      intro q hq
      apply Finset.le_inf'
      intro p hp
      exact hdom p (Finset.mem_sdiff.1 hp).1 q (Finset.mem_sdiff.1 hq).2
    have h2 : (T \ Q).card • a ≤ ∑ p ∈ T \ Q, w p :=
      Finset.card_nsmul_le_sum _ _ _ fun p hp => Finset.inf'_le _ hp
    have ha : 0 ≤ a := Finset.le_inf' _ _ fun p _ => hw p
    have h3 : (Q \ T).card • a ≤ (T \ Q).card • a := by
      simp only [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) ha
    linarith

end MixedPB.MWEffLemma

open MixedPB MixedPB.MWEffLemma in
theorem solution {n : ℕ} {P : Type*} [Fintype P] [DecidableEq P]
    (I : Instance n P) (hI : IsMultiwinnerInstance I) (v : GreedyVariant) (B_G : ℝ)
    (P₀ : Finset P) (hG : IsGreedyOutcome I v B_G ∅ P₀) :
    ∀ Q : Finset P, FeasibleAt I B_G Q → welfare I Q ≤ welfare I P₀ := by
  have hc := hI.1
  have hE : IsGreedyOutcome I .earlyStopping B_G ∅ P₀ := by
    cases v
    · exact (multiwinner_greedy_variants_equivalent I hI B_G ∅ P₀).1 hG
    · exact hG
  obtain ⟨hdom, hcard⟩ := early_final I hc B_G ∅ P₀ hE (by simp)
  intro Q hQ
  rw [welfare_eq, welfare_eq]
  simp only [hc, mul_one]
  exact exchange (fun p => ((supporters I p).card : ℝ)) (fun p => by positivity) P₀ Q
    (fun p hp q hq => by exact_mod_cast hdom p hp q hq) (hcard Q hQ)
