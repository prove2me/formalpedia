-- Prove2me | solution 1 for MultiunitProphetEVT.lemma_B_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T17:15:03.527879+00:00
-- url     : https://prove2.me/submissions/4c21bb62-59ea-4212-8e1d-b77cfb841203

import Mathlib
import Definitions.hex_ad.hex_20.Def_MultiunitProphetEVT_WSeq

namespace MultiunitProphetEVT
end MultiunitProphetEVT

open MultiunitProphetEVT Set

theorem solution (γ : ℝ) (hγ : γ ∈ Ioo (0 : ℝ) 1) :
    (∀ k : ℕ, 2 ≤ k →
      wSeq γ k = Real.Gamma ((k : ℝ) + 1) * Real.Gamma (2 + γ) / Real.Gamma ((k : ℝ) + 1 + γ) *
          wSeq γ 1 +
        1 / (1 - γ) * (Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 + γ)) *
          ∑ r ∈ Finset.Icc 2 k,
            Real.Gamma ((r : ℝ) + γ) / Real.Gamma ((r : ℝ) + 1) * (r : ℝ) ^ (1 - γ)) ∧
    (∀ k : ℕ, 2 ≤ k →
      Real.Gamma ((k : ℝ) + 1) * Real.Gamma (2 + γ) / Real.Gamma ((k : ℝ) + 1 + γ) * wSeq γ 1 =
        1 / (1 - γ) * (Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 + γ)) *
          Real.Gamma (1 + γ)) ∧
    (∀ k : ℕ, 1 ≤ k →
      wSeq γ k = 1 / (1 - γ) * (Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 + γ)) *
        ∑ r ∈ Finset.Icc 1 k,
          Real.Gamma ((r : ℝ) + γ) / Real.Gamma ((r : ℝ) + 1) * (r : ℝ) ^ (1 - γ)) := by
  obtain ⟨hγ0, hγ1⟩ := hγ
  have h1g : (1 : ℝ) - γ ≠ 0 := by linarith
  have h1pg : (1 : ℝ) + γ ≠ 0 := by linarith
  have hw1 : wSeq γ 1 = (1 - γ ^ 2)⁻¹ := by simp [wSeq]
  have hwS : ∀ k : ℕ, 1 ≤ k → wSeq γ (k + 1) = ((k + 1 : ℝ) / ((k + 1 : ℝ) + γ)) * wSeq γ k +
        (1 / ((k + 1 : ℝ) + γ)) * ((k + 1 : ℝ) ^ (1 - γ) / (1 - γ)) := by
    intro k hk
    rw [wSeq, if_neg (by omega)]
  have hGpos : ∀ s : ℝ, 0 < s → Real.Gamma s ≠ 0 := fun s hs => (Real.Gamma_pos_of_pos hs).ne'
  -- part (41)
  have h41 : ∀ k : ℕ, 1 ≤ k →
      wSeq γ k = 1 / (1 - γ) * (Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 + γ)) *
        ∑ r ∈ Finset.Icc 1 k,
          Real.Gamma ((r : ℝ) + γ) / Real.Gamma ((r : ℝ) + 1) * (r : ℝ) ^ (1 - γ) := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      rw [hw1]
      simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_one, Real.one_rpow, mul_one]
      rw [show (1 : ℝ) + 1 + γ = (1 + γ) + 1 by ring, Real.Gamma_add_one h1pg,
        show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two]
      have := hGpos (1 + γ) (by linarith)
      have h3 : (1 : ℝ) - γ ^ 2 = (1 - γ) * (1 + γ) := by ring
      rw [h3]
      field_simp
    | succ k hk ih =>
      rw [hwS k hk, ih, Finset.sum_Icc_succ_top (by omega)]
      have hk0 : (k : ℝ) + 1 ≠ 0 := by positivity
      have hkg : (k : ℝ) + 1 + γ ≠ 0 := by positivity
      have hG1 := hGpos ((k : ℝ) + 1) (by positivity)
      have hG2 := hGpos ((k : ℝ) + 1 + γ) (by positivity)
      push_cast
      rw [show (k : ℝ) + 1 + 1 = ((k : ℝ) + 1) + 1 by ring, Real.Gamma_add_one hk0,
        show (k : ℝ) + 1 + 1 + γ = ((k : ℝ) + 1 + γ) + 1 by ring, Real.Gamma_add_one hkg,
        show (k : ℝ) + 1 + γ = ((k : ℝ) + 1 + γ) by ring]
      field_simp
  have h2 : ∀ k : ℕ, 2 ≤ k →
      Real.Gamma ((k : ℝ) + 1) * Real.Gamma (2 + γ) / Real.Gamma ((k : ℝ) + 1 + γ) * wSeq γ 1 =
        1 / (1 - γ) * (Real.Gamma ((k : ℝ) + 1) / Real.Gamma ((k : ℝ) + 1 + γ)) *
          Real.Gamma (1 + γ) := by
    intro k hk
    rw [hw1, show (2 : ℝ) + γ = (1 + γ) + 1 by ring, Real.Gamma_add_one h1pg]
    have hG2 := hGpos ((k : ℝ) + 1 + γ) (by positivity)
    have h3 : (1 : ℝ) - γ ^ 2 = (1 - γ) * (1 + γ) := by ring
    rw [h3]
    field_simp
  refine ⟨?_, h2, h41⟩
  intro k hk
  rw [h41 k (by omega), h2 k hk]
  have hsplit : ∑ r ∈ Finset.Icc 1 k,
        Real.Gamma ((r : ℝ) + γ) / Real.Gamma ((r : ℝ) + 1) * (r : ℝ) ^ (1 - γ) =
      Real.Gamma (1 + γ) + ∑ r ∈ Finset.Icc 2 k,
        Real.Gamma ((r : ℝ) + γ) / Real.Gamma ((r : ℝ) + 1) * (r : ℝ) ^ (1 - γ) := by
    rw [← Finset.add_sum_Ioc_eq_sum_Icc (by omega)]
    simp only [Nat.cast_one, Real.one_rpow, mul_one]
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.Gamma_two, div_one]
    rfl
  rw [hsplit]
  ring
