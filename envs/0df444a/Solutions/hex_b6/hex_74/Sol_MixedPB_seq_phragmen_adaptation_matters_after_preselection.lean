-- Prove2me | solution 1 for MixedPB.seq_phragmen_adaptation_matters_after_preselection
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:38:45.215812+00:00
-- url     : https://prove2.me/submissions/23472616-af09-445f-b2b7-a607594337a8

import Theorems.hex_5a.hex_fe.Thm_MixedPB_exists_seq_phragmen_outcome
import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
set_option autoImplicit false
open MixedPB

namespace PhragAdaptAux

/-- Voter 0 approves `p₀` (cost 10, pre-selected) and `a` (cost 1); voter 1 approves `a` and
`b` (cost 3/2). -/
noncomputable def I0 : Instance 2 (Fin 3) where
  budget := 1
  approvals := ![{0, 1}, {1, 2}]
  cost := ![10, 1, 3 / 2]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> simp
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

lemma supp0 : supporters I0 0 = {0} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp1 : supporters I0 1 = {0, 1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp2 : supporters I0 2 = {1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma c0 : I0.cost 0 = 10 := rfl
lemma c1 : I0.cost 1 = 1 := rfl
lemma c2 : I0.cost 2 = 3 / 2 := rfl

noncomputable abbrev π0 : Fin 2 → ℝ := equalSplitPayment I0 {0}
lemma pi_0 : π0 0 = 10 := by
  simp only [π0, equalSplitPayment]
  have : ({0} : Finset (Fin 3)) ∩ I0.approvals 0 = {0} := by decide
  rw [this, Finset.sum_singleton, supp0, c0]; simp
lemma pi_1 : π0 1 = 0 := by
  simp only [π0, equalSplitPayment]
  have : ({0} : Finset (Fin 3)) ∩ I0.approvals 1 = ∅ := by decide
  rw [this, Finset.sum_empty]

noncomputable abbrev B0 : ℝ := 23 / 2

lemma cost_0 : costSet I0 {0} = 10 := by unfold costSet; rw [Finset.sum_singleton, c0]
lemma cost_01 : costSet I0 (insert 1 {0}) = 11 := by
  unfold costSet; rw [Finset.sum_insert (by decide), Finset.sum_singleton, c0, c1]; norm_num
lemma cost_02 : costSet I0 (insert 2 {0}) = 23 / 2 := by
  unfold costSet; rw [Finset.sum_insert (by decide), Finset.sum_singleton, c0, c2]; norm_num

lemma aff1 : AffordableAt I0 B0 {0} 1 := ⟨by decide, by rw [cost_0, c1]; norm_num⟩
lemma aff2 : AffordableAt I0 B0 {0} 2 := ⟨by decide, by rw [cost_0, c2]; norm_num⟩

lemma not_stop : ¬ (ExhaustiveAt I0 B0 {0} ∨ ∀ q, AffordableAt I0 B0 {0} q → supporters I0 q = ∅) := by
  rintro (hex | hnone)
  · have := hex 1 (by decide); rw [cost_0, c1] at this; norm_num at this
  · have := hnone 1 aff1; rw [supp1] at this; simp at this

lemma adapted_unique (ℓf : Fin 2 → ℝ) (T : Finset (Fin 3))
    (h : SeqPhragmenRun I0 B0 π0 {0} ℓf T) : T = insert 1 {0} := by
  cases h with
  | stop _ _ hstop => exact absurd hstop not_stop
  | step _ _ _ _ p t haff ht hmin hrest =>
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by fin_cases p <;> simp) with rfl | rfl | rfl
    · exact absurd (Finset.mem_singleton_self _) haff.1
    · cases hrest with
      | stop _ _ _ => rfl
      | step _ _ _ _ q _ haffq _ _ _ =>
        exfalso
        obtain ⟨hqS, hfit⟩ := haffq
        rw [cost_01] at hfit
        fin_cases q
        · exact hqS (by decide)
        · exact hqS (by decide)
        · simp only [Fin.reduceFinMk] at hfit; rw [c2] at hfit; norm_num at hfit
    · exfalso
      have ht' : phragmenEarned I0 π0 2 t = I0.cost 2 := ht
      unfold phragmenEarned at ht'
      rw [supp2, Finset.sum_singleton, pi_1, c2] at ht'
      have htv : t = 3 / 2 := by
        rcases le_total 0 (t - 0) with h0 | h0
        · rw [max_eq_right h0] at ht'; linarith
        · rw [max_eq_left h0] at ht'; norm_num at ht'
      have hm := hmin 1 aff1 1 (by rw [htv]; norm_num)
      unfold phragmenEarned at hm
      rw [supp1, Finset.sum_pair (by decide), pi_0, pi_1, c1] at hm
      norm_num at hm

lemma orig_unique (ℓf : Fin 2 → ℝ) (T : Finset (Fin 3))
    (h : SeqPhragmenOrigRun I0 B0 π0 {0} ℓf T) : T = insert 2 {0} := by
  cases h with
  | stop _ _ hstop => exact absurd hstop not_stop
  | step _ _ _ _ p t haff ht hmin hrest =>
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by fin_cases p <;> simp) with rfl | rfl | rfl
    · exact absurd (Finset.mem_singleton_self _) haff.1
    · exfalso
      have ht' : phragmenEarnedOrig I0 π0 1 t = I0.cost 1 := ht
      unfold phragmenEarnedOrig at ht'
      rw [supp1, Finset.sum_pair (by decide), pi_0, pi_1, c1] at ht'
      have hm := hmin 2 aff2 (3 / 2) (by linarith)
      unfold phragmenEarnedOrig at hm
      rw [supp2, Finset.sum_singleton, pi_1, c2] at hm
      norm_num at hm
    · cases hrest with
      | stop _ _ _ => rfl
      | step _ _ _ _ q _ haffq _ _ _ =>
        exfalso
        obtain ⟨hqS, hfit⟩ := haffq
        rw [cost_02] at hfit
        fin_cases q
        · exact hqS (by decide)
        · simp only [Fin.reduceFinMk] at hfit; rw [c1] at hfit; norm_num at hfit
        · exact hqS (by decide)

lemma orig_exists : ∃ ℓf Q, SeqPhragmenOrigRun I0 B0 π0 {0} ℓf Q := by
  refine ⟨_, _, SeqPhragmenOrigRun.step π0 {0} _ _ 2 (3 / 2) aff2 ?_ ?_
    (SeqPhragmenOrigRun.stop _ _ (Or.inl ?_))⟩
  · unfold phragmenEarnedOrig; rw [supp2, Finset.sum_singleton, pi_1, c2]; norm_num
  · intro q hq s hs
    fin_cases q
    · exact absurd (Finset.mem_singleton_self _) hq.1
    · unfold phragmenEarnedOrig
      simp only [Fin.mk_one]
      rw [supp1, Finset.sum_pair (by decide), pi_0, pi_1, c1]; linarith
    · unfold phragmenEarnedOrig
      simp only [Fin.reduceFinMk]
      rw [supp2, Finset.sum_singleton, pi_1, c2]; linarith
  · intro p hp
    rw [cost_02]
    fin_cases p
    · exact absurd (by decide) hp
    · simp only [Fin.mk_one]; rw [c1]; norm_num
    · exact absurd (by decide) hp

lemma welfare_01 : welfare I0 (insert 1 {0}) = 12 := by
  unfold welfare costSatisfaction costSet
  rw [Fin.sum_univ_two]
  have e0 : insert (1 : Fin 3) {0} ∩ I0.approvals 0 = {0, 1} := by decide
  have e1 : insert (1 : Fin 3) {0} ∩ I0.approvals 1 = {1} := by decide
  rw [e0, e1, Finset.sum_pair (by decide), Finset.sum_singleton, c0, c1]; norm_num
lemma welfare_02 : welfare I0 (insert 2 {0}) = 23 / 2 := by
  unfold welfare costSatisfaction costSet
  rw [Fin.sum_univ_two]
  have e0 : insert (2 : Fin 3) {0} ∩ I0.approvals 0 = {0} := by decide
  have e1 : insert (2 : Fin 3) {0} ∩ I0.approvals 1 = {2} := by decide
  rw [e0, e1, Finset.sum_singleton, Finset.sum_singleton, c0, c2]; norm_num

end PhragAdaptAux

open PhragAdaptAux in
theorem solution :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)) (B : ℝ),
      (∃ Q, IsSeqPhragmenOutcome I B (equalSplitPayment I P₀) P₀ Q) ∧
      (∃ ℓf Q, SeqPhragmenOrigRun I B (equalSplitPayment I P₀) P₀ ℓf Q) ∧
      ∀ Q Q', IsSeqPhragmenOutcome I B (equalSplitPayment I P₀) P₀ Q →
        (∃ ℓf, SeqPhragmenOrigRun I B (equalSplitPayment I P₀) P₀ ℓf Q') →
          Q ≠ Q' ∧ welfare I Q' < welfare I Q := by
  refine ⟨2, 3, I0, {0}, B0, ?_, orig_exists, ?_⟩
  · obtain ⟨Q, hQ, -⟩ := exists_seq_phragmen_outcome I0 B0 π0 {0}
    exact ⟨Q, hQ⟩
  · rintro Q Q' ⟨ℓf, hQ⟩ ⟨ℓf', hQ'⟩
    rw [adapted_unique ℓf Q hQ, orig_unique ℓf' Q' hQ', welfare_01, welfare_02]
    exact ⟨by decide, by norm_num⟩
