-- Prove2me | solution 1 for ProperEqExtensive.Sec4.lemma_4_5_bound
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:16:47.989832+00:00
-- url     : https://prove2.me/submissions/7de9607a-4fda-4392-bacd-cfc64b486158

import Mathlib
import Theorems.hex_80.hex_0d.Thm_ProperEqExtensive_Sec4_argmax_mass_bounds

namespace ProperEqExtensive.Sec4

theorem lemma_4_5_bound' {κ : Type} [Fintype κ] (V : Finset (κ → ℝ))
    (hV : ∀ s ∈ V, ∀ k, s k = 0 ∨ s k = 1) (lam : (κ → ℝ) → ℝ) (hlam : ∀ s ∈ V, 0 ≤ lam s)
    (σ : κ) (s0 : κ → ℝ) (hs0 : s0 ∈ V) (hs0σ : s0 σ = 1)
    (hmax : ∀ s ∈ V, s σ = 1 → lam s ≤ lam s0) (d : ℕ) (hd : 0 < d) (εh : ℝ) (hεh0 : 0 ≤ εh)
    (hεh : εh ≤ 1 / (2 * (V.card : ℝ) ^ 2 * d)) (s : κ → ℝ)
    (hs : lam s ≤ εh * (∑ t ∈ V, lam t • t) σ) :
    lam s ≤ lam s0 / (2 * V.card * d) := by
  obtain ⟨-, hup⟩ := argmax_mass_bounds V hV lam hlam σ s0 hs0 hs0σ hmax
  have hN : (0 : ℝ) < V.card := by exact_mod_cast Finset.card_pos.mpr ⟨s0, hs0⟩
  have hd' : (0 : ℝ) < d := by exact_mod_cast hd
  have hl0 := hlam s0 hs0
  set x := (∑ t ∈ V, lam t • t) σ
  set N : ℝ := (V.card : ℝ)
  -- λ(s) ≤ ε̂ x ≤ ε̂ N λ(s0) ≤ λ(s0) / (2 N d)
  have h1 : lam s ≤ εh * (N * lam s0) := hs.trans (mul_le_mul_of_nonneg_left hup hεh0)
  have h2 : εh * (N * lam s0) ≤ 1 / (2 * N ^ 2 * d) * (N * lam s0) :=
    mul_le_mul_of_nonneg_right hεh (by positivity)
  have h3 : 1 / (2 * N ^ 2 * d) * (N * lam s0) = lam s0 / (2 * N * d) := by
    field_simp
  linarith

end ProperEqExtensive.Sec4

theorem solution {κ : Type} [Fintype κ] (V : Finset (κ → ℝ))
    (hV : ∀ s ∈ V, ∀ k, s k = 0 ∨ s k = 1) (lam : (κ → ℝ) → ℝ) (hlam : ∀ s ∈ V, 0 ≤ lam s)
    (σ : κ) (s0 : κ → ℝ) (hs0 : s0 ∈ V) (hs0σ : s0 σ = 1)
    (hmax : ∀ s ∈ V, s σ = 1 → lam s ≤ lam s0) (d : ℕ) (hd : 0 < d) (εh : ℝ) (hεh0 : 0 ≤ εh)
    (hεh : εh ≤ 1 / (2 * (V.card : ℝ) ^ 2 * d)) (s : κ → ℝ)
    (hs : lam s ≤ εh * (∑ t ∈ V, lam t • t) σ) :
    lam s ≤ lam s0 / (2 * V.card * d) :=
  ProperEqExtensive.Sec4.lemma_4_5_bound' V hV lam hlam σ s0 hs0 hs0σ hmax d hd εh hεh0 hεh s hs
