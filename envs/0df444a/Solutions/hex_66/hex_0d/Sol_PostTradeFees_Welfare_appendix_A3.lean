-- Prove2me | solution 1 for PostTradeFees.Welfare.appendix_A3
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:53:39.61204+00:00
-- url     : https://prove2.me/submissions/a43507e9-8672-4916-9df9-4aced0db8159

import Mathlib
import Definitions.hex_e0.hex_4c.Def_PostTradeFees_Welfare_Model

open PostTradeFees.Welfare

private theorem stationary_return_chain (p q a b c : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hs : a + b + c = 1) (hi : a * p = b) (hx : a * q = c) :
    ∀ φ : Fin 3 → ℝ,
      MarkovChain.IsStationary !![1 - p - q, p, q; 1, 0, 0; 1, 0, 0] φ ↔
        φ = ![a, b, c] := by
  intro φ
  constructor
  · rintro ⟨⟨_, hsum⟩, hfix⟩
    rw [Fin.sum_univ_three] at hsum
    have h1 : φ 0 * p = φ 1 := by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hfix 1
    have h2 : φ 0 * q = φ 2 := by
      simpa [Matrix.vecMul, dotProduct, Fin.sum_univ_three] using congrFun hfix 2
    have h0 : φ 0 = a := calc
      φ 0 = φ 0 * (a + b + c) := by rw [hs, mul_one]
      _ = a * (φ 0 + φ 1 + φ 2) := by rw [← hi, ← hx, ← h1, ← h2]; ring
      _ = a := by rw [hsum, mul_one]
    rw [h0, hi] at h1
    rw [h0, hx] at h2
    funext i
    fin_cases i
    · exact h0
    · exact h1.symm
    · exact h2.symm
  · rintro rfl
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro i
      fin_cases i
      · exact ha
      · exact hb
      · exact hc
    · rw [Fin.sum_univ_three]
      exact hs
    · funext i
      fin_cases i <;> simp [Matrix.vecMul, dotProduct, Fin.sum_univ_three] <;>
        linarith only [hi, hx]

theorem solution (N : ℕ) (hN : 1 < N) :
    (∀ φ : Fin 3 → ℝ,
      MarkovChain.IsStationary (chainAll N) φ ↔
        φ = ![(2 / 3 : ℝ), 1 / (3 * (N : ℝ)), ((N : ℝ) - 1) / (3 * (N : ℝ))]) ∧
    (∀ φ : Fin 3 → ℝ,
      MarkovChain.IsStationary (chainOwn N) φ ↔
        φ = ![2 * (N : ℝ) / (2 * (N : ℝ) + 1),
               1 / (2 * (N : ℝ) + 1), (0 : ℝ)]) := by
  have hn : (1 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hn0 : (0 : ℝ) < (N : ℝ) := lt_trans zero_lt_one hn
  simp only [chainAll, chainOwn, chain, if_true, if_false]
  constructor
  · apply stationary_return_chain
    · norm_num
    · positivity
    · exact div_nonneg (sub_nonneg.mpr hn.le) (by positivity)
    · field_simp
      ring
    · field_simp
    · field_simp
  · apply stationary_return_chain
    · positivity
    · positivity
    · exact le_rfl
    · field_simp
      ring
    · field_simp
    · exact mul_zero _
