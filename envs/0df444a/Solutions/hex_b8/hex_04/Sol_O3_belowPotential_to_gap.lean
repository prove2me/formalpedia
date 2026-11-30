-- Prove2me | solution 1 for O3.belowPotential_to_gap
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-28T02:11:08.374219+00:00
-- url     : https://prove2.me/submissions/40fe31d6-196f-47b1-9d89-1068f7e86da6

import Definitions.hex_06.hex_23.Def_O3_BelowTwo
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_1d.hex_1f.Def_O3_Stage4AlgebraRadius

set_option autoImplicit true
open O3
namespace O3
theorem _root_.solution {A sigma D phiXa phiXlambda psiStar h : ℝ}
    (hA : 0 < A) (hsigma : 0 < sigma)
    (hinvariant : A * phiXa ≤ psiStar)
    (hevaluation : psiStar ≤ h + A * phiXlambda)
    (hh : h ≤ D ^ 2 / (2 * sigma)) :
    phiXa - phiXlambda ≤ D ^ 2 / (2 * sigma * A) := by
  have hden : 0 < 2 * sigma * A := mul_pos (mul_pos (by norm_num) hsigma) hA
  have hcombined : A * (phiXa - phiXlambda) ≤ h := by
    linarith
  have hbudget : A * (phiXa - phiXlambda) ≤ D ^ 2 / (2 * sigma) :=
    hcombined.trans hh
  have hscale : 0 ≤ 2 * sigma := by positivity
  have hmul := mul_le_mul_of_nonneg_left hbudget hscale
  rw [le_div_iff₀ hden]
  have hsigma_ne : 2 * sigma ≠ 0 := ne_of_gt (by positivity)
  calc
    (phiXa - phiXlambda) * (2 * sigma * A) =
        (2 * sigma) * (A * (phiXa - phiXlambda)) := by ring
    _ ≤ (2 * sigma) * (D ^ 2 / (2 * sigma)) := hmul
    _ = D ^ 2 := by field_simp [hsigma_ne]
end O3
