-- Prove2me | solution 1 for DuelingMultiPieces.theorem_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:18:20.578745+00:00
-- url     : https://prove2.me/submissions/c43b93c1-0817-474f-b9a2-2db1013cdc6a

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame
import Theorems.hex_16.hex_61.Thm_DuelingMultiPieces_proposition_1
import Theorems.hex_55.hex_50.Thm_DuelingMultiPieces_proposition_2
import Theorems.hex_9a.hex_ef.Thm_DuelingMultiPieces_proposition_3

open DuelingMultiPieces MeasureTheory Set

/-- Combine the `k = 2` strategy and the `k ≥ 3` strategies. -/
noncomputable def combineSA (S2 : (ℝ → ℝ) → AliceStrategy (kCutGame 2))
    (S3 : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k)) :
    (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k)
  | 2 => S2
  | k => S3 k

theorem solution :
    (∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ →
      ∃ C : ℝ, ∃ T₀ : ℕ, ∃ SA : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k),
      ∀ k : ℕ, 2 ≤ k → ∀ T : ℕ, T₀ ≤ T →
        ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
          ∀ SB : BobStrategy (kCutGame k), IsMyopic (kCutGame k) vB SB →
            regA (kCutGame k) vA vB (SA k vA) SB T ≤ C * Real.sqrt ((T : ℝ) * k) * Real.log ((T : ℝ) * k)) ∧
    (∃ c : ℝ, 0 < c ∧ ∃ T₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ T : ℕ, T₀ ≤ T →
      ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ → ∀ vA : ℝ → ℝ, IsDensity δ Δ vA →
        ∀ SA : AliceStrategy (kCutGame k),
          ∃ vB : ℝ → ℝ, IsDensity (δ / 2) (2 * Δ) vB ∧
            ∃ SB : BobStrategy (kCutGame k), IsMyopic (kCutGame k) vB SB ∧
              c * Real.sqrt (T : ℝ) / (k : ℝ) ^ ((3 : ℝ) / 2) ≤ regA (kCutGame k) vA vB SA SB T) := by
  refine ⟨?_, proposition_3⟩
  intro δ Δ hδ hδΔ
  obtain ⟨SA1, C1, T1, h1⟩ := proposition_1 δ Δ hδ hδΔ
  obtain ⟨C2, T2, SA2, h2⟩ := proposition_2 δ Δ hδ hδΔ
  set M := max (max C1 C2) 0
  have hM0 : 0 ≤ M := le_max_right _ _
  refine ⟨M, max (max T1 T2) 1, combineSA SA1 SA2, fun k hk T hT vA vB hvA hvB SB hSB => ?_⟩
  have hT1 : (1 : ℝ) ≤ (T : ℝ) := by exact_mod_cast le_trans (le_max_right _ _) hT
  have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (show 1 ≤ k by omega)
  have hTk : (1 : ℝ) ≤ (T : ℝ) * k := by nlinarith
  have hS0 : 0 ≤ Real.sqrt ((T : ℝ) * k) := Real.sqrt_nonneg _
  have hL0 : 0 ≤ Real.log ((T : ℝ) * k) := Real.log_nonneg hTk
  rcases (show k = 2 ∨ ∃ n, k = n + 3 by
    rcases Nat.lt_or_ge k 3 with h | h
    · left; omega
    · right; exact ⟨k - 3, by omega⟩) with h | ⟨n, rfl⟩
  · subst h
    have := h1 T (le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hT) vA vB hvA hvB SB hSB
    refine this.trans ?_
    have hs : Real.sqrt (T : ℝ) ≤ Real.sqrt ((T : ℝ) * ((2 : ℕ) : ℝ)) :=
      Real.sqrt_le_sqrt (by push_cast; nlinarith)
    have hl : Real.log (T : ℝ) ≤ Real.log ((T : ℝ) * ((2 : ℕ) : ℝ)) :=
      Real.log_le_log (by linarith) (by push_cast; nlinarith)
    have hl0 : 0 ≤ Real.log (T : ℝ) := Real.log_nonneg hT1
    have hs0 : 0 ≤ Real.sqrt (T : ℝ) := Real.sqrt_nonneg _
    have hC : C1 ≤ M := le_trans (le_max_left _ _) (le_max_left _ _)
    calc C1 * Real.sqrt (T : ℝ) * Real.log (T : ℝ)
        ≤ M * Real.sqrt (T : ℝ) * Real.log (T : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ hl0
          exact mul_le_mul_of_nonneg_right hC hs0
      _ ≤ M * Real.sqrt ((T : ℝ) * ((2 : ℕ) : ℝ)) * Real.log ((T : ℝ) * ((2 : ℕ) : ℝ)) := by
          apply mul_le_mul _ hl hl0 (by positivity)
          exact mul_le_mul_of_nonneg_left hs hM0
  · have := h2 (n + 3) (by omega) T (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hT)
      vA vB hvA hvB SB hSB
    refine this.trans ?_
    have hC : C2 ≤ M := le_trans (le_max_right _ _) (le_max_left _ _)
    apply mul_le_mul_of_nonneg_right _ hL0
    exact mul_le_mul_of_nonneg_right hC hS0
