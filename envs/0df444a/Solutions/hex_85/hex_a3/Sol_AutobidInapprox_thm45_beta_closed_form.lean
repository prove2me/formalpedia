-- Prove2me | solution 1 for AutobidInapprox.thm45_beta_closed_form
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T15:46:00.698043+00:00
-- url     : https://prove2.me/submissions/31fdb80f-a425-4ee7-ba8d-04a2afdbdb3a

import Mathlib

theorem solution (δ ε : ℝ) (hδ : 0 < δ) (hε : 0 < ε) (d s nC : ℕ) (hd : 1 ≤ d)
    (hs : 1 ≤ s) (M lam K η β : ℝ) (hM : M = 2 / δ) (hlam : lam = 2 * d / δ)
    (hK : K = lam * M * (s - 1) / ε) (hη : η = δ * nC / (d * (s * M + K))) (hβ : β = η * M) :
    β = δ ^ 2 * ε * nC / (d * (s * δ * ε + 2 * d * (s - 1))) ∧ β ≤ δ * nC / (d * s) := by
  have hd' : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hs' : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hn : (0 : ℝ) ≤ nC := Nat.cast_nonneg _
  have hden : 0 < s * δ * ε + 2 * d * (s - 1) := by
    have : 0 < s * δ * ε := by positivity
    nlinarith
  have hform : β = δ ^ 2 * ε * nC / (d * (s * δ * ε + 2 * d * (s - 1))) := by
    subst hβ hη hK hlam hM
    have h1 : (0:ℝ) < d := by linarith
    have h2 : (0:ℝ) < s := by linarith
    field_simp
  refine ⟨hform, ?_⟩
  rw [hform, div_le_div_iff₀ (by positivity) (by positivity)]
  have hds : (0:ℝ) ≤ 2 * d * (s - 1) := by nlinarith
  have : δ ^ 2 * ε * nC * (d * s) ≤ δ * nC * (d * (s * δ * ε)) := le_of_eq (by ring)
  calc δ ^ 2 * ε * nC * (d * s) ≤ δ * nC * (d * (s * δ * ε)) := this
    _ ≤ δ * nC * (d * (s * δ * ε + 2 * d * (s - 1))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        linarith
