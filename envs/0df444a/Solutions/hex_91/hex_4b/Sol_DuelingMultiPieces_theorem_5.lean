-- Prove2me | solution 1 for DuelingMultiPieces.theorem_5
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T22:17:41.64977+00:00
-- url     : https://prove2.me/submissions/156cf0a7-5f01-4e40-a79d-0660fbdecc58

import Mathlib
import Definitions.hex_d9.hex_0f.Def_DuelingMultiPieces_Model
import Definitions.hex_1f.hex_97.Def_DuelingMultiPieces_RepeatedGame
import Theorems.hex_55.hex_df.Thm_DuelingMultiPieces_proposition_7
import Theorems.hex_a9.hex_95.Thm_DuelingMultiPieces_proposition_8
import Theorems.hex_7a.hex_c7.Thm_DuelingMultiPieces_proposition_9

open DuelingMultiPieces MeasureTheory Set

/-- Combine the `k = 2` strategy and the `k ≥ 3` strategies. -/
noncomputable def combineSA (S2 : (ℝ → ℝ) → AliceStrategy (kCutGame 2))
    (S3 : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k)) :
    (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k)
  | 2 => S2
  | k => S3 k

lemma combineSA_two (S2 : (ℝ → ℝ) → AliceStrategy (kCutGame 2))
    (S3 : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k)) : combineSA S2 S3 2 = S2 := rfl

lemma combineSA_ge (S2 : (ℝ → ℝ) → AliceStrategy (kCutGame 2))
    (S3 : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k)) (n : ℕ) :
    combineSA S2 S3 (n + 3) = S3 (n + 3) := rfl

lemma T_div_log_nonneg (T : ℕ) : 0 ≤ (T : ℝ) / Real.log (T : ℝ) :=
  div_nonneg (Nat.cast_nonneg T) (Real.log_natCast_nonneg T)

theorem solution :
    (∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ →
      ∃ C : ℝ, ∃ SA : (k : ℕ) → (ℝ → ℝ) → AliceStrategy (kCutGame k),
      ∀ α : ℝ, α < 1 → ∀ c : ℝ, 0 < c → ∃ T₀ : ℕ, ∀ k : ℕ, 2 ≤ k → ∀ T : ℕ, T₀ ≤ T →
        ∀ vA vB : ℝ → ℝ, IsDensity δ Δ vA → IsDensity δ Δ vB →
          ∀ SB : BobStrategy (kCutGame k),
            regB (kCutGame k) vB (SA k vA) SB T ≤ c * (T : ℝ) ^ α →
              regA (kCutGame k) vA vB (SA k vA) SB T ≤
                C * (T : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4) / Real.log (T : ℝ)) ∧
    (∀ k : ℕ, 2 ≤ k → ∀ β : ℝ, β < 1 → ∀ δ Δ : ℝ, 0 < δ → δ ≤ Δ →
      ∀ vA : ℝ → ℝ, IsDensity δ Δ vA → ∀ SA : AliceStrategy (kCutGame k),
    (∀ α : ℝ, α < 1 → ∀ c : ℝ, 0 < c → ∃ C : ℝ, ∃ T₀ : ℕ, ∀ T : ℕ, T₀ ≤ T →
      ∀ vB : ℝ → ℝ, IsDensity (δ / 4) (7 * Δ / 4) vB → ∀ SB : BobStrategy (kCutGame k),
        regB (kCutGame k) vB SA SB T ≤ c * (T : ℝ) ^ α →
          regA (kCutGame k) vA vB SA SB T ≤ C * (T : ℝ) ^ β) →
    ∃ vB : ℝ → ℝ, IsDensity (δ / 4) (7 * Δ / 4) vB ∧ ∃ C' : ℝ, ∃ c'' : ℝ, 0 < c'' ∧ ∃ T₁ : ℕ,
      ∀ T : ℕ, T₁ ≤ T → ∃ SB : BobStrategy (kCutGame k),
        regB (kCutGame k) vB SA SB T ≤ C' * (T : ℝ) ^ β ∧
          c'' * (T : ℝ) ≤ regA (kCutGame k) vA vB SA SB T) := by
  refine ⟨?_, fun k hk β hβ δ Δ hδ hδΔ vA hvA SA hSA =>
    proposition_9 k hk β hβ δ Δ hδ hδΔ vA hvA SA hSA⟩
  intro δ Δ hδ hδΔ
  obtain ⟨SA7, C7, h7⟩ := proposition_7 δ Δ hδ hδΔ
  obtain ⟨C8, SA8, h8⟩ := proposition_8 δ Δ hδ hδΔ
  set M := max (max C7 C8) 0
  refine ⟨M, combineSA SA7 SA8, fun α hα c hc => ?_⟩
  obtain ⟨T7, hT7⟩ := h7 α hα c hc
  obtain ⟨T8, hT8⟩ := h8 α hα c hc
  refine ⟨max T7 T8, fun k hk T hT vA vB hvA hvB SB hB => ?_⟩
  have hM0 : 0 ≤ M := le_max_right _ _
  have hX := T_div_log_nonneg T
  have hk1 : (1 : ℝ) ≤ (k : ℝ) ^ ((3 : ℝ) / 4) :=
    Real.one_le_rpow (by exact_mod_cast (show 1 ≤ k by omega)) (by norm_num)
  have hgoal : ∀ C' : ℝ, C' ≤ M →
      C' * (T : ℝ) / Real.log (T : ℝ) ≤ M * (T : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4) / Real.log (T : ℝ) := by
    intro C' hC'
    have e1 : C' * (T : ℝ) / Real.log (T : ℝ) = C' * ((T : ℝ) / Real.log (T : ℝ)) := by ring
    have e2 : M * (T : ℝ) * (k : ℝ) ^ ((3 : ℝ) / 4) / Real.log (T : ℝ) =
        (M * (k : ℝ) ^ ((3 : ℝ) / 4)) * ((T : ℝ) / Real.log (T : ℝ)) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ hX
    calc C' ≤ M := hC'
      _ = M * 1 := by ring
      _ ≤ M * (k : ℝ) ^ ((3 : ℝ) / 4) := mul_le_mul_of_nonneg_left hk1 hM0
  rcases (show k = 2 ∨ ∃ n, k = n + 3 by
    rcases Nat.lt_or_ge k 3 with h | h
    · left; omega
    · right; exact ⟨k - 3, by omega⟩) with h | ⟨n, rfl⟩
  · subst h
    have := hT7 T (le_trans (le_max_left _ _) hT) vA vB hvA hvB SB hB
    refine this.trans ?_
    exact hgoal C7 (le_trans (le_max_left _ _) (le_max_left _ _))
  · have := hT8 (n + 3) (by omega) T (le_trans (le_max_right _ _) hT) vA vB hvA hvB SB hB
    refine this.trans ?_
    have e1 : C8 * (T : ℝ) * ((n + 3 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / Real.log (T : ℝ) =
        C8 * ((n + 3 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((T : ℝ) / Real.log (T : ℝ)) := by ring
    have e2 : M * (T : ℝ) * ((n + 3 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) / Real.log (T : ℝ) =
        M * ((n + 3 : ℕ) : ℝ) ^ ((3 : ℝ) / 4) * ((T : ℝ) / Real.log (T : ℝ)) := by ring
    rw [e1, e2]
    apply mul_le_mul_of_nonneg_right _ hX
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    exact le_trans (le_max_right _ _) (le_max_left _ _)
