-- Prove2me | solution 1 for MixedPB.seq_phragmen_original_fails_mixed_pjr_plus
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T04:42:08.458949+00:00
-- url     : https://prove2.me/submissions/84cff84f-d142-49c0-91ad-c7ae771b1177

import Definitions.hex_5e.hex_0a.Def_MixedPB_SeqPhragmenOriginal
import Definitions.hex_b5.hex_6b.Def_MixedPB_EqualSplit
set_option autoImplicit false
open MixedPB

namespace PhragOrigFailAux

/-- Voter 0 approves `p₀` (cost 10, pre-selected) and `p` (cost 1); voter 1 approves `p`;
voter 2 approves `q` (cost 5/2). Budget `B = 3`. -/
noncomputable def I0 : Instance 3 (Fin 3) where
  budget := 3
  approvals := ![{0, 1}, {1}, {2}]
  cost := ![10, 1, 5 / 2]
  n_pos := by norm_num
  budget_pos := by norm_num
  cost_pos := fun p => by fin_cases p <;> simp
  support_nonempty := fun p => by
    fin_cases p
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩
    · exact ⟨2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩⟩

lemma supp0 : supporters I0 0 = {0} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp1 : supporters I0 1 = {0, 1} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma supp2 : supporters I0 2 = {2} := by
  ext i; unfold supporters; rw [Finset.mem_filter]; fin_cases i <;> simp [I0]
lemma c0 : I0.cost 0 = 10 := rfl
lemma c1 : I0.cost 1 = 1 := rfl
lemma c2 : I0.cost 2 = 5 / 2 := rfl
lemma hB : I0.budget = 3 := rfl

noncomputable abbrev π0 : Fin 3 → ℝ := equalSplitPayment I0 {0}
lemma pi_0 : π0 0 = 10 := by
  simp only [π0, equalSplitPayment]
  have : ({0} : Finset (Fin 3)) ∩ I0.approvals 0 = {0} := by decide
  rw [this, Finset.sum_singleton, supp0, c0]; simp
lemma pi_1 : π0 1 = 0 := by
  simp only [π0, equalSplitPayment]
  have : ({0} : Finset (Fin 3)) ∩ I0.approvals 1 = ∅ := by decide
  rw [this, Finset.sum_empty]
lemma pi_2 : π0 2 = 0 := by
  simp only [π0, equalSplitPayment]
  have : ({0} : Finset (Fin 3)) ∩ I0.approvals 2 = ∅ := by decide
  rw [this, Finset.sum_empty]

lemma cost_0 : costSet I0 {0} = 10 := by unfold costSet; rw [Finset.sum_singleton, c0]
lemma cost_02 : costSet I0 (insert 2 {0}) = 25 / 2 := by
  unfold costSet; rw [Finset.sum_insert (by decide), Finset.sum_singleton, c0, c2]; norm_num
lemma Bt : costSet I0 {0} + 1 * I0.budget = 13 := by rw [cost_0, hB]; norm_num

lemma aff1 : AffordableAt I0 13 {0} 1 := ⟨by decide, by rw [cost_0, c1]; norm_num⟩
lemma aff2 : AffordableAt I0 13 {0} 2 := ⟨by decide, by rw [cost_0, c2]; norm_num⟩

lemma orig_unique (ℓf : Fin 3 → ℝ) (T : Finset (Fin 3))
    (h : SeqPhragmenOrigRun I0 13 π0 {0} ℓf T) : T = insert 2 {0} := by
  cases h with
  | stop _ _ hstop =>
    exfalso
    rcases hstop with hex | hnone
    · have := hex 1 (by decide); rw [cost_0, c1] at this; norm_num at this
    · have := hnone 1 aff1; rw [supp1] at this; simp at this
  | step _ _ _ _ p t haff ht hmin hrest =>
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by fin_cases p <;> simp) with rfl | rfl | rfl
    · exact absurd (Finset.mem_singleton_self _) haff.1
    · exfalso
      have ht' : phragmenEarnedOrig I0 π0 1 t = I0.cost 1 := ht
      unfold phragmenEarnedOrig at ht'
      rw [supp1, Finset.sum_pair (by decide), pi_0, pi_1, c1] at ht'
      have hm := hmin 2 aff2 (5 / 2) (by linarith)
      unfold phragmenEarnedOrig at hm
      rw [supp2, Finset.sum_singleton, pi_2, c2] at hm
      norm_num at hm
    · cases hrest with
      | stop _ _ _ => rfl
      | step _ _ _ _ q _ haffq _ _ _ =>
        exfalso
        obtain ⟨hqS, hfit⟩ := haffq
        rw [cost_02] at hfit
        rcases (show q = 0 ∨ q = 1 ∨ q = 2 by fin_cases q <;> simp) with rfl | rfl | rfl
        · exact hqS (by decide)
        · rw [c1] at hfit; norm_num at hfit
        · exact hqS (by decide)

lemma orig_exists : ∃ ℓf Q, SeqPhragmenOrigRun I0 13 π0 {0} ℓf Q := by
  refine ⟨_, _, SeqPhragmenOrigRun.step π0 {0} _ _ 2 (5 / 2) aff2 ?_ ?_
    (SeqPhragmenOrigRun.stop _ _ (Or.inl ?_))⟩
  · unfold phragmenEarnedOrig; rw [supp2, Finset.sum_singleton, pi_2, c2]; norm_num
  · intro q hq s hs
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by fin_cases q <;> simp) with rfl | rfl | rfl
    · exact absurd (Finset.mem_singleton_self _) hq.1
    · unfold phragmenEarnedOrig
      rw [supp1, Finset.sum_pair (by decide), pi_0, pi_1, c1]; linarith
    · unfold phragmenEarnedOrig
      rw [supp2, Finset.sum_singleton, pi_2, c2]; linarith
  · intro p hp
    rw [cost_02]
    rcases (show p = 0 ∨ p = 1 ∨ p = 2 by fin_cases p <;> simp) with rfl | rfl | rfl
    · exact absurd (by decide) hp
    · rw [c1]; norm_num
    · exact absurd (by decide) hp

end PhragOrigFailAux

open PhragOrigFailAux in
theorem solution :
    ∃ (n m : ℕ) (I : Instance n (Fin m)) (P₀ : Finset (Fin m)),
      (∃ ℓf Q, SeqPhragmenOrigRun I (costSet I P₀ + 1 * I.budget) (equalSplitPayment I P₀) P₀ ℓf Q) ∧
      ∀ ℓf Q, SeqPhragmenOrigRun I (costSet I P₀ + 1 * I.budget) (equalSplitPayment I P₀) P₀ ℓf Q →
        ∃ N' : Finset (Fin n), N'.Nonempty ∧ ∃ p ∈ commonApproved I N' \ Q,
          costSet I (Q.filter fun q => ∃ i ∈ N', q ∈ I.approvals i) + I.cost p
            ≤ 1 * (N'.card : ℝ) * I.budget / (n : ℝ) := by
  refine ⟨3, 3, I0, {0}, ?_, ?_⟩
  · rw [Bt]; exact orig_exists
  · intro ℓf Q h
    rw [Bt] at h
    have hQ := orig_unique ℓf Q h
    subst hQ
    refine ⟨{1}, Finset.singleton_nonempty _, 1, ?_, ?_⟩
    · rw [Finset.mem_sdiff]
      refine ⟨?_, by decide⟩
      unfold commonApproved; rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ _, ?_⟩
      intro i hi; rw [Finset.mem_singleton] at hi; subst hi; simp [I0]
    · have hf : ((insert 2 {0} : Finset (Fin 3)).filter fun q => ∃ i ∈ ({1} : Finset (Fin 3)), q ∈ I0.approvals i) = ∅ := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, iff_false]
        rintro ⟨hq, i, rfl, hqi⟩
        rcases hq with rfl | rfl <;> simp [I0] at hqi
      rw [hf, c1, hB]; simp [costSet]
