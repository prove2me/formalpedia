-- Prove2me | solution 2 for QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth.coe_splitIntegralAuxiliaryCoordinate
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-13T10:22:18.950486+00:00
-- url     : https://prove2.me/submissions/2c1e877b-aa2f-4cb9-8d00-43a84a6ae1a9

import Definitions.hex_6a.hex_7a.Def_QEC_Coding_AlgebraicGeometry_Towers_ResidualPolynomial
import Mathlib.RingTheory.DedekindDomain.IntegralClosure
import Definitions.hex_88.hex_dd.Def_QEC_Coding_AlgebraicGeometry_Towers_SplitIntegralClosure
set_option autoImplicit false
open Polynomial
open QEC QEC.Coding QEC.Coding.AlgebraicGeometry QEC.Coding.AlgebraicGeometry.F256GarciaStichtenoth
noncomputable section
variable {K : Type*} [Field K] [Algebra F256 K]
theorem solution
    (Q : RationalPlace F256 K) (P : GlobalPlace F256 K) (x : K)
    (hx : P.order x = -1)
    (hregular : GlobalPlace.RegularAt Q.place x) :
    (splitIntegralAuxiliaryCoordinate Q P x hx hregular :
        StepField P x hx) =
      stepAuxiliaryCoordinate P x hx := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold StepField; try unfold stepAuxiliaryCoordinate; first | rfl | simp_all | ring | omega | grind | aesop)
