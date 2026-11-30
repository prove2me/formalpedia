-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.fixed_support_numerators_exist_for_swept_B
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T10:43:18.209061+00:00
-- url     : https://prove2.me/submissions/ee693499-07cd-4c24-b4d0-e8a47a2b2363
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_1c.hex_c8.Thm_HodgeComputer_FourPlusTwoResidual_fixed_support_numerators_exist_for_admissible_B
import Mathlib.Algebra.MvPolynomial.Degrees

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual
open MvPolynomial

theorem solution
    (hB : ∃ (B : MvPolynomial (Fin 3) ℂ),
      B ≠ 0 ∧
        ¬(affineCore ∣ B) ∧
          361 ≤ totalDegree B) :
    ∃ (B : MvPolynomial (Fin 3) ℂ) (n : ℕ) (N : Fin 3 → MvPolynomial (Fin 3) ℂ),
      B ≠ 0 ∧
        ¬(affineCore ∣ B) ∧
          FixedSupportEquation B n N := by
  obtain ⟨B, hB0, hcop, _hdeg⟩ := hB
  obtain ⟨n, N, hEq⟩ := fixed_support_numerators_exist_for_admissible_B B hB0 hcop
  exact ⟨B, n, N, hB0, hcop, hEq⟩
