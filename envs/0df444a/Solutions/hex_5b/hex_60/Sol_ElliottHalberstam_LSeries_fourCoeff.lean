-- Prove2me | solution 1 for ElliottHalberstam.LSeries_fourCoeff
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-13T13:13:35.549662+00:00
-- url     : https://prove2.me/submissions/4553e342-238a-4aa1-beeb-c24e64e92a0b

import Mathlib
import Definitions.hex_77.hex_7e.Def_EH_SiegelCoefficients

section
open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation

namespace ElliottHalberstam

variable {q1 q2 q3 : ℕ}

theorem LSeriesSummable_toArithmeticFunction {N : ℕ} (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeriesSummable ↗(toArithmeticFunction (χ ·)) s :=
  (LSeriesSummable_congr _ fun h ↦ (χ.apply_eq_toArithmeticFunction_apply h).symm).mpr
    (χ.LSeriesSummable_of_one_lt_re hs)

theorem LSeries_toArithmeticFunction {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeries ↗(toArithmeticFunction (χ ·)) s = LFunction χ s := by
  rw [LFunction_eq_LSeries χ hs]
  exact (LSeries_congr χ.apply_eq_toArithmeticFunction_apply s).symm

/-- `∑ (1 ⋆ χ)(n) n^{-s} = ζ(s) L(s, χ)`. -/
theorem LSeries_zetaMul {N : ℕ} [NeZero N] (χ : DirichletCharacter ℂ N) {s : ℂ}
    (hs : 1 < s.re) : LSeries ↗(zetaMul χ) s = riemannZeta s * LFunction χ s := by
  have hz : LSeriesSummable ↗((zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℂ) s :=
    LSeriesSummable_zeta_iff.mpr hs
  rw [zetaMul, ArithmeticFunction.LSeries_mul' hz (LSeriesSummable_toArithmeticFunction χ hs),
    LSeries_toArithmeticFunction χ hs]
  congr 1
  exact LSeries_zeta_eq_riemannZeta hs

end ElliottHalberstam
end

open ArithmeticFunction hiding log
open scoped ComplexOrder
open DirichletCharacter LSeries
open scoped LSeries.notation
open ElliottHalberstam
variable {q1 q2 q3 : ℕ}
theorem solution [NeZero q1] [NeZero q2] [NeZero q3] (χ1 : DirichletCharacter ℂ q1)
    (χ2 : DirichletCharacter ℂ q2) (χ3 : DirichletCharacter ℂ q3) {s : ℂ} (hs : 1 < s.re) :
    LSeries ↗(fourCoeff χ1 χ2 χ3) s
      = riemannZeta s * (LFunction χ1 s * (LFunction χ2 s * LFunction χ3 s)) := by
  rw [fourCoeff, ArithmeticFunction.LSeries_mul' (LSeriesSummable_zetaMul χ1 hs)
    (ArithmeticFunction.LSeriesSummable_mul (LSeriesSummable_toArithmeticFunction χ2 hs)
      (LSeriesSummable_toArithmeticFunction χ3 hs)),
    ArithmeticFunction.LSeries_mul' (LSeriesSummable_toArithmeticFunction χ2 hs)
      (LSeriesSummable_toArithmeticFunction χ3 hs), LSeries_zetaMul χ1 hs,
    LSeries_toArithmeticFunction χ2 hs, LSeries_toArithmeticFunction χ3 hs]
  ring
