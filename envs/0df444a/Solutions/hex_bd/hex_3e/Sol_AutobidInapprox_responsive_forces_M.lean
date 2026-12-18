-- Prove2me | solution 1 for AutobidInapprox.responsive_forces_M
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T11:37:17.826749+00:00
-- url     : https://prove2.me/submissions/c38aa23c-54f5-4d03-adb5-fd890c69a5cf

import Mathlib

theorem solution (M ε μ c s msafe : ℝ) (hM : 0 < M) (hε : 0 < ε) (hμ : μ < 1)
    (hsafe : msafe = (1 - μ) * M / (1 + ε)) (hcs : 1 + c * s = (1 + ε) / (1 - μ))
    (t₁ T : ℕ) (hT : t₁ < T) (m : ℕ → ℝ) (hmM : ∀ τ ∈ Finset.Ioc t₁ T, m τ ≤ M)
    (h10 : (1 / ((T : ℝ) - t₁)) * ∑ τ ∈ Finset.Ioc t₁ T, m τ ≥ min M ((1 + c * s) * msafe)) :
    ∀ τ ∈ Finset.Ioc t₁ T, m τ = M := by
  -- the threshold equals `M`
  have h1μ : 0 < 1 - μ := by linarith
  have hthr : (1 + c * s) * msafe = M := by
    rw [hcs, hsafe]; field_simp
  rw [hthr, min_self] at h10
  have hn : ((Finset.Ioc t₁ T).card : ℝ) = (T : ℝ) - t₁ := by
    rw [Nat.card_Ioc]; push_cast [Nat.cast_sub hT.le]; ring
  have hpos : (0 : ℝ) < (T : ℝ) - t₁ := by
    have : (t₁ : ℝ) < T := by exact_mod_cast hT
    linarith
  -- the sum is at least `card · M`
  have hsum : ((Finset.Ioc t₁ T).card : ℝ) * M ≤ ∑ τ ∈ Finset.Ioc t₁ T, m τ := by
    rw [hn]
    rw [ge_iff_le, one_div, ← div_eq_inv_mul, le_div_iff₀ hpos] at h10
    linarith
  -- each term is at most `M`, so every term equals `M`
  have hdiff : ∑ τ ∈ Finset.Ioc t₁ T, (M - m τ) = 0 := by
    apply le_antisymm
    · rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]; linarith
    · exact Finset.sum_nonneg (fun τ hτ => by linarith [hmM τ hτ])
  intro τ hτ
  have := (Finset.sum_eq_zero_iff_of_nonneg (fun τ hτ => by linarith [hmM τ hτ])).1 hdiff τ hτ
  linarith
