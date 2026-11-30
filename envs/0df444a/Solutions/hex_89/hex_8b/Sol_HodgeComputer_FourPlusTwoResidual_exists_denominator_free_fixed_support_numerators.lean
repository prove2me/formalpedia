-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.exists_denominator_free_fixed_support_numerators
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T11:12:10.366711+00:00
-- url     : https://prove2.me/submissions/b00ce2ea-d998-4773-83c9-189a1a541e91
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Theorems.hex_cc.hex_e7.Thm_HodgeComputer_FourPlusTwoResidual_exists_rational_affine_twisted_current
import Theorems.hex_fc.hex_50.Thm_HodgeComputer_FourPlusTwoResidual_denominator_free_numerators_of_rational_affine_twisted_current

set_option autoImplicit false
noncomputable section

open HodgeComputer.FourPlusTwoResidual

theorem solution :
    ∃ (N : Fin 3 → MvPolynomial (Fin 3) ℂ),
      2 * (∑ i, N i * MvPolynomial.pderiv i affineCore) -
          3 * affineCore * (∑ i, MvPolynomial.pderiv i (N i)) =
        3 * MvPolynomial.X 1 ^ 3 :=
  denominator_free_numerators_of_rational_affine_twisted_current
    exists_rational_affine_twisted_current
