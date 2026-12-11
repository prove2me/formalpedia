-- Prove2me | solution 1 for Suzuki2026.tight_frame
-- status  : ACCEPTED   (prove)
-- author  : @Songyang Zhang
-- created : 2026-12-11T03:07:11.735049+00:00
-- url     : https://prove2.me/submissions/1e80840b-b78b-43fe-be0b-70fb814b95f6

import Definitions.hex_bb.hex_21.Def_Suzuki2026_Defs
import Theorems.hex_bb.hex_7e.Thm_Suzuki2026_P0_projector
import Mathlib

open Matrix

open Suzuki2026

theorem solution {n : ℕ} (hn : 1 ≤ n) : ∑ x : Bits n, rhoCan x = (2 : ℂ) • P0 n := by
  have hPP := (P0_projector hn).2.1
  have hket : ∑ x : Bits n, ket x = 1 := by
    ext y z
    rw [Matrix.sum_apply]
    simp only [ket, Matrix.single_apply]
    by_cases h : y = z
    · subst h; simp
    · rw [Matrix.one_apply_ne h]
      apply Finset.sum_eq_zero
      intro x _
      rw [if_neg]
      rintro ⟨rfl, rfl⟩
      exact h rfl
  unfold rhoCan
  rw [← Finset.smul_sum, ← Finset.sum_mul, ← Finset.mul_sum, hket, Matrix.mul_one, hPP]
