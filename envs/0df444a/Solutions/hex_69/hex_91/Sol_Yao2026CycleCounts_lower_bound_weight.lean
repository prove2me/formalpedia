-- Prove2me | solution 1 for Yao2026CycleCounts.lower_bound_weight
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-13T15:24:26.555879+00:00
-- url     : https://prove2.me/submissions/ea293655-2e46-4a1e-ac59-085b8ece5f84

import Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
import Mathlib
open Yao2026CycleCounts

open Finset Filter Topology

theorem solution {N c α : ℝ} (hN : 0 < N) {k : ℕ} (hk : 2 ≤ k) :
    N / (2 * k) * (c * N ^ (α - 1)) ^ (k - 1) * (c * N ^ (α - 1) * ((k : ℝ) - 1) ^ (-α))
      = c ^ k / (2 * k * ((k : ℝ) - 1) ^ α) * N ^ (1 - k * (1 - α)) := by
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  have hj1 : (1:ℝ) ≤ j := by exact_mod_cast (show 1 ≤ j by omega)
  have hk1 : (0:ℝ) < ((j + 1 : ℕ) : ℝ) - 1 := by push_cast; linarith
  have hkα : (0:ℝ) < (((j + 1 : ℕ) : ℝ) - 1) ^ α := Real.rpow_pos_of_pos hk1 _
  have e1 : (c * N ^ (α - 1)) ^ (j + 1 - 1) * (c * N ^ (α - 1)) = c ^ (j + 1) * N ^ (((j + 1 : ℕ) : ℝ) * (α - 1)) := by
    rw [show j + 1 - 1 = j by omega, ← pow_succ, mul_pow, mul_comm (((j + 1 : ℕ) : ℝ)), Real.rpow_mul hN.le,
      Real.rpow_natCast]
  have e2 : N ^ (1 - ((j + 1 : ℕ) : ℝ) * (1 - α)) = N * N ^ (((j + 1 : ℕ) : ℝ) * (α - 1)) := by
    rw [show 1 - ((j + 1 : ℕ) : ℝ) * (1 - α) = 1 + ((j + 1 : ℕ) : ℝ) * (α - 1) by ring, Real.rpow_add hN, Real.rpow_one]
  calc N / (2 * ((j + 1 : ℕ) : ℝ)) * (c * N ^ (α - 1)) ^ (j + 1 - 1) * (c * N ^ (α - 1) * (((j + 1 : ℕ) : ℝ) - 1) ^ (-α))
      = N / (2 * ((j + 1 : ℕ) : ℝ)) * ((c * N ^ (α - 1)) ^ (j + 1 - 1) * (c * N ^ (α - 1))) * ((((j + 1 : ℕ) : ℝ) - 1) ^ α)⁻¹ := by
        rw [Real.rpow_neg hk1.le]; ring
    _ = _ := by
        rw [e1, e2]; field_simp


