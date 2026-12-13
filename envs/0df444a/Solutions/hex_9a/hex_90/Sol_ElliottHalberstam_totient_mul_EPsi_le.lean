-- Prove2me | solution 1 for ElliottHalberstam.totient_mul_EPsi_le
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:21:06.522852+00:00
-- url     : https://prove2.me/submissions/77b6b962-3d0c-4fdf-9f6b-dc56831e8b7b

import Mathlib
import Definitions.hex_7c.hex_7d.Def_EH_CharacterExpansion
import Theorems.hex_06.hex_09.Thm_ElliottHalberstam_totient_mul_abs_psiMod_sub_le

open Finset ArithmeticFunction
open ElliottHalberstam
theorem solution {q : ℕ} [NeZero q] (x : ℝ) :
    (q.totient : ℝ) * EPsi x q ≤
      ‖psiChar x (1 : DirichletCharacter ℂ q) - (Chebyshev.psi x : ℂ)‖ +
        ∑ χ ∈ (univ.erase (1 : DirichletCharacter ℂ q)), ‖psiChar x χ‖ := by
  have hφ : (0 : ℝ) < q.totient := by exact_mod_cast Nat.totient_pos.2 (NeZero.pos q)
  have : Nonempty (ZMod q)ˣ := ⟨1⟩
  rw [← le_div_iff₀' hφ]
  refine ciSup_le fun a ↦ ?_
  rw [le_div_iff₀' hφ]
  exact totient_mul_abs_psiMod_sub_le x a
