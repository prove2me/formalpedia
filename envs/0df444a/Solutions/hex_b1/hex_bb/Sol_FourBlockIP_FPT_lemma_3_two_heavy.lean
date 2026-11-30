-- Prove2me | solution 1 for FourBlockIP.FPT.lemma_3_two_heavy
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T15:11:18.175669+00:00
-- url     : https://prove2.me/submissions/7cc72d35-8918-4e72-9e50-f2b75769be56

import Mathlib

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι] {n : ℕ} (v : ι → Fin n → ℝ)
    (lam : ι → ℝ) (hlam : ∀ i, 0 ≤ lam i) (i1 i2 : ι) (hne : i1 ≠ i2)
    (h1 : 1 ≤ lam i1) (h2 : 1 ≤ lam i2) :
    ∃ μ ν : ι → ℝ, (∀ i, 0 ≤ μ i) ∧ (∀ i, 0 ≤ ν i) ∧
      ∑ i, μ i = ∑ i, lam i ∧ ∑ i, ν i = ∑ i, lam i ∧
      ∑ i, μ i • v i = ∑ i, lam i • v i - (v i1 - v i2) ∧
      ∑ i, ν i • v i = ∑ i, lam i • v i + (v i1 - v i2) := by
  refine ⟨lam - Pi.single i1 1 + Pi.single i2 1, lam + Pi.single i1 1 - Pi.single i2 1,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    by_cases ha : i = i1
    · subst ha; simp [hne]; linarith
    · by_cases hb : i = i2
      · subst hb; simp [ha]; linarith [hlam i]
      · simp [ha, hb, hlam i]
  · intro i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_apply]
    by_cases ha : i = i1
    · subst ha; simp [hne]; linarith [hlam i]
    · by_cases hb : i = i2
      · subst hb; simp [ha]; linarith
      · simp [ha, hb, hlam i]
  · simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  · simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
  · simp only [Pi.add_apply, Pi.sub_apply, add_smul, sub_smul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    simp [Pi.single_apply, ite_smul]
    abel
  · simp only [Pi.add_apply, Pi.sub_apply, add_smul, sub_smul, Finset.sum_add_distrib,
      Finset.sum_sub_distrib]
    simp [Pi.single_apply, ite_smul]
    abel
