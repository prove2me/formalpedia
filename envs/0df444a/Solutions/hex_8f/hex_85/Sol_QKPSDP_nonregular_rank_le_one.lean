-- Prove2me | solution 1 for QKPSDP.nonregular_rank_le_one
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-07T15:42:35.714681+00:00
-- url     : https://prove2.me/submissions/9c08eaaa-328f-4804-bf72-37ad39df46e9

import Mathlib
import Definitions.hex_b6.hex_8b.Def_QKPSDP_Assumption1
import Definitions.hex_79.hex_c1.Def_QKPSDP_K
import Definitions.hex_a8.hex_ca.Def_QKPSDP_IsRegular
import Theorems.hex_6b.hex_48.Thm_QKPSDP_proposition_3_1

open Matrix

theorem solution {n r : ℕ} [NeZero r] (a : Fin n → ℝ) (τ : ℝ)
    (ha : QKPSDP.Assumption1 a τ) (R : Matrix (Fin n) (Fin r) ℝ) (hR : R ∈ QKPSDP.K a τ)
    (hnreg : ¬ QKPSDP.IsRegular a τ R) : R.rank ≤ 1 := by
  have hN : R ∈ QKPSDP.N a τ := by
    rw [← QKPSDP.proposition_3_1 a τ ha]
    exact ⟨hR, hnreg⟩
  rcases hN with h0 | ⟨v, -, -, rfl⟩
  · rw [Set.mem_singleton_iff.mp h0, Matrix.rank_zero]
    exact Nat.zero_le _
  · exact Matrix.rank_vecMulVec_le _ _
