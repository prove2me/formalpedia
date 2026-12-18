-- Prove2me | solution 1 for DuelingMultiPieces.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:18:33.601029+00:00
-- url     : https://prove2.me/submissions/2ffbf76e-f957-47e1-9c35-c3c002cb33c6

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame
import Theorems.hex_c2.hex_d3.Thm_DuelingMultiPieces_proposition_4
import Theorems.hex_8f.hex_e9.Thm_DuelingMultiPieces_proposition_5

open DuelingMultiPieces MeasureTheory Set

theorem solution (α : ℝ) (hα : α ∈ Ioo (-1 / 2 : ℝ) 1) :
    (∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ →
      ∃ SA : (ℝ → ℝ) → AliceStrategy (kCutGame 2), ∃ C : ℝ, ∀ c : ℝ, 0 < c → ∃ T₀ : ℕ,
      ∀ T : ℕ, T₀ ≤ T → ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
        ∀ SB : BobStrategy (kCutGame 2),
          regB (kCutGame 2) vB (SA vA) SB T ≤ c * (T : ℝ) ^ α →
            regA (kCutGame 2) vA vB (SA vA) SB T ≤
              C * (T : ℝ) ^ ((2 + α) / 3) * Real.log (T : ℝ) ^ ((2 : ℝ) / 3)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ C' : ℝ, 0 < C' ∧ ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T → ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ → ∀ vA : ℝ → ℝ, IsDensity δ Δ vA →
        ∀ SA : AliceStrategy (kCutGame 2),
          ∃ vB : ℝ → ℝ, IsDensity (δ / 2) (2 * Δ) vB ∧ ∃ SB : BobStrategy (kCutGame 2),
            regB (kCutGame 2) vB SA SB T ≤ C' * (T : ℝ) ^ α ∧
              c * (T : ℝ) ^ ((2 + α) / 3) ≤ regA (kCutGame 2) vA vB SA SB T) := by
  refine ⟨fun δ Δ hδ hδΔ => proposition_4 δ Δ hδ hδΔ α hα, ?_⟩
  obtain ⟨c, hc, C', hC', T₀, h⟩ := proposition_5 α hα
  refine ⟨c / 2, by positivity, C', hC', T₀, fun T hT δ Δ hδ hδΔ vA hvA SA => ?_⟩
  obtain ⟨vB, hvB, SB, h1, h2⟩ := h 2 le_rfl T hT δ Δ hδ hδΔ vA hvA SA
  refine ⟨vB, hvB, SB, h1, ?_⟩
  have e : c / 2 * (T : ℝ) ^ ((2 + α) / 3) = c * (T : ℝ) ^ ((2 + α) / 3) / ((2 : ℕ) : ℝ) := by
    push_cast; ring
  rw [e]; exact h2
