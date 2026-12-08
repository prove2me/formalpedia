-- Prove2me | solution 1 for LowRankShifts.MatPoly.corollary_3_3
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-07T23:11:31.990101+00:00
-- url     : https://prove2.me/submissions/0c48d836-d118-4c6f-8abe-4bc4097edec5

import Mathlib
import Definitions.hex_1c.hex_c7.Def_ZamirInversion581_Mult_Uniform
import Theorems.hex_6f.hex_2d.Thm_LowRankShifts_MatPoly_lemma_3_2

open Matrix

set_option autoImplicit false

theorem solution {p : ℕ} [Fact p.Prime] (n m r : ℕ) {β : Type*}
    (D : Matrix (Fin n) (Fin m) (ZMod p) → PMF β) (g : Matrix (Fin n) (Fin m) (ZMod p) → β) :
    let α : ℝ := ZamirInversion581.Mult.unifMean fun X => (D X (g X)).toReal
    let q : Matrix (Fin n) (Fin m) (ZMod p) → ℝ := fun A =>
      ZamirInversion581.Mult.unifMean
        fun UV : Matrix (Fin n) (Fin r) (ZMod p) × Matrix (Fin m) (Fin r) (ZMod p) =>
          (D (A + UV.1 * UV.2ᵀ) (g (A + UV.1 * UV.2ᵀ))).toReal
    (1 - 4 * ((p : ℝ) ^ (2 * r))⁻¹ / α ≤
        ZamirInversion581.Mult.unifProb fun A => α / 2 ≤ q A) ∧
    (∀ ε : ℝ, 0 < ε → 1 / 2 + ε ≤ α →
      1 - 4 * ((p : ℝ) ^ (2 * r))⁻¹ / ε ^ 2 ≤
        ZamirInversion581.Mult.unifProb fun A => 1 / 2 + ε / 2 ≤ q A) := by
  intro α q
  have hf : ∀ X, (fun X => (D X (g X)).toReal) X ∈ Set.Icc (0 : ℝ) 1 := by
    intro X
    refine ⟨ENNReal.toReal_nonneg, ?_⟩
    have h := (D X).coe_le_one (g X)
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h)
  obtain ⟨-, h2, h3⟩ := LowRankShifts.MatPoly.lemma_3_2 (p := p) n m r
    (fun X => (D X (g X)).toReal)
  exact ⟨h2 hf, h3 hf⟩
