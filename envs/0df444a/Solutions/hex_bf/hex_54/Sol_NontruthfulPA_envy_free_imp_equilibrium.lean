-- Prove2me | solution 1 for NontruthfulPA.envy_free_imp_equilibrium
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-05T23:24:26.688399+00:00
-- url     : https://prove2.me/submissions/1724a0d4-2106-4945-b1e2-8f6b801c7f1e

import Mathlib
import Definitions.hex_fa.hex_68.Def_NontruthfulPA_Model

open NontruthfulPA

lemma efe_posVec_nonneg {k : ℕ} {α : ℕ → ℝ} (hα : IsPosVec k α) (i : ℕ) : 0 ≤ α i := by
  rcases lt_or_ge i k with h | h
  · exact (hα.1 i h).le
  · exact (hα.2.2 i h).ge

lemma efe_posVec_step {k : ℕ} {α : ℕ → ℝ} (hα : IsPosVec k α) (t : ℕ) :
    0 ≤ α t - α (t + 1) := by
  rcases lt_or_ge (t + 1) k with h | h
  · exact sub_nonneg.mpr (hα.2.1 t (t + 1) (Nat.le_succ t) h)
  · rw [hα.2.2 (t + 1) h]; simpa using efe_posVec_nonneg hα t

lemma efe_rank_step {n : ℕ} {σ : Equiv.Perm (Fin n)} {b : Fin n → ℝ} (hb0 : ∀ i, 0 ≤ b i)
    (hσ : Orders σ b) (t : ℕ) : rankBids σ b (t + 1) ≤ rankBids σ b t := by
  unfold rankBids padBids
  by_cases h1 : t + 1 < n
  · have h0 : t < n := by omega
    rw [dif_pos h1, dif_pos h0]
    apply hσ
    simp [Fin.lt_def]
  · rw [dif_neg h1]
    split_ifs
    · exact hb0 _
    · exact le_rfl

lemma efe_dev_ge {n : ℕ} {σ : Equiv.Perm (Fin n)} {b : Fin n → ℝ} (hb0 : ∀ i, 0 ≤ b i)
    (hσ : Orders σ b) (p r : ℕ) (x : ℝ) (t : ℕ) (ht : r < t) :
    rankBids σ b t ≤ devBids (rankBids σ b) p r x t := by
  unfold devBids insertRank removeRank
  rw [if_neg (by omega), if_neg (by omega)]
  split_ifs with h
  · have := efe_rank_step hb0 hσ (t - 1)
    rwa [show t - 1 + 1 = t by omega] at this
  · rw [show t - 1 + 1 = t by omega]

theorem solution {k n : ℕ} (hkn : k ≤ n) {α β : ℕ → ℝ} (hα : IsPosVec k α)
    (hβ : IsPosVec k β) {v b : Fin n → ℝ} (hv0 : ∀ i, 0 ≤ v i) {σ : Equiv.Perm (Fin n)}
    (hb0 : ∀ i, 0 ≤ b i) (hσ : Orders σ b) :
    (IsEnvyFree (payV k α) β v b σ → IsPDEquilibrium (payV k α) β v b σ) ∧
      (IsEnvyFree (payS α) β v b σ → IsPDEquilibrium (payS α) β v b σ) := by
  constructor
  · intro hEF
    refine ⟨hb0, hσ, fun i r => ?_⟩
    have h := hEF i (σ.symm r)
    rw [Equiv.apply_symm_apply] at h
    have hp : payV k α (rankBids σ b) r ≤
        payV k α (devBids (rankBids σ b) (σ i) r (b i)) r := by
      unfold payV
      apply Finset.sum_le_sum
      intro t ht
      rw [Finset.mem_Ico] at ht
      exact mul_le_mul_of_nonneg_left (efe_dev_ge hb0 hσ _ _ _ _ (by omega))
        (efe_posVec_step hα t)
    linarith
  · intro hEF
    refine ⟨hb0, hσ, fun i r => ?_⟩
    have h := hEF i (σ.symm r)
    rw [Equiv.apply_symm_apply] at h
    have hp : payS α (rankBids σ b) r ≤
        payS α (devBids (rankBids σ b) (σ i) r (b i)) r := by
      unfold payS
      exact mul_le_mul_of_nonneg_left (efe_dev_ge hb0 hσ _ _ _ _ (by omega))
        (efe_posVec_nonneg hα _)
    linarith
