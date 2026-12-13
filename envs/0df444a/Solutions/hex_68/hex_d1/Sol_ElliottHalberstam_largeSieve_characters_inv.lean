-- Prove2me | solution 1 for ElliottHalberstam.largeSieve_characters_inv
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:24:59.172363+00:00
-- url     : https://prove2.me/submissions/d8c49a6e-3a4e-49ed-b33e-371e21857b3d

import Mathlib
import Definitions.hex_fc.hex_10.Def_EH_LargeSieveCharacters
import Theorems.hex_db.hex_a3.Thm_ElliottHalberstam_largeSieve_farey
import Theorems.hex_63.hex_a8.Thm_ElliottHalberstam_sum_primitive_le

open Finset
open ElliottHalberstam
open scoped Classical
theorem solution {Q : ℕ} (hQ : 1 ≤ Q) (M : ℤ) (N : ℕ) (a : ℕ → ℂ) :
    ∑ q ∈ Icc 1 Q, (q : ℝ) / q.totient *
        ∑ χ : DirichletCharacter ℂ q with χ.IsPrimitive,
          ‖∑ n ∈ range N, a n * χ⁻¹ (-((M + n : ℤ) : ZMod q))‖ ^ 2 ≤
      (4 * N + 5 * (Q : ℝ) ^ 2 + 4) * ∑ n ∈ range N, ‖a n‖ ^ 2 := by
  refine le_trans (sum_le_sum fun q hq ↦ ?_) (largeSieve_farey hQ (M : ℝ) N a)
  rw [mem_Icc] at hq
  have : NeZero q := ⟨by omega⟩
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 hq.1
  rw [div_mul_eq_mul_div, div_le_iff₀ hφ, mul_comm _ (q.totient : ℝ)]
  exact sum_primitive_le M N a
