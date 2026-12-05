-- Prove2me | solution 1 for WeilConjectures.CurveTrace.finite_H_const_one
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T19:11:09.317429+00:00
-- url     : https://prove2.me/submissions/a3d0bbb3-cd9d-46d1-8a91-f5b07f27e4bc

import Mathlib
import Definitions.hex_65.hex_ee.Def_WeilConjectures_CurveTrace_HcCoeff
import Definitions.hex_e9.hex_ba.Def_WeilConjectures_Etale_CurveCohomologyHeavy2
import Theorems.hex_f1.hex_1c.Thm_AlgebraicCurve_Pic0_finite_and_card_torsion_le_of_natCast_ne_zero

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.CurveTrace.finite_H_const_one`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.CurveTrace

open WeilConjectures.Etale WeilConjectures.Etale.TorsionColim

set_option backward.isDefEq.respectTransparency.types false

section Curve

variable {X : Scheme.{0}} [IsIntegral X] {k : Type} [Field k] [IsAlgClosed k]
  (c : X ⟶ Spec (CommRingCat.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c]
  (n : ℕ) [NeZero n] (hn : (n : k) ≠ 0)

include c hn in

/-- $H^1$ of a curve with finite constant coefficients is finite -/
theorem _root_.solution : Finite ((const X (zmodAb.{0} n)).H 1) := by
  let := ffAlg c
  have := hasPrincipalDivisors_ff c
  have := WeilConjectures.isCurveOver_functionField c
  have hfin := (AlgebraicCurve.Pic0.finite_and_card_torsion_le_of_natCast_ne_zero k X.functionField
    (exists_transcendental_finiteDimensional c) n (NeZero.ne n) hn).1
  have e₁ := (HConstMuEquiv c n hn 1).trans ((H1muEquivPic c n hn).trans
    (Curve.torsPicEquiv n (NeZero.ne n)).symm)
  have e₂ : (tors (AlgebraicCurve.Pic0 k X.functionField) n) ≃
      {x : AlgebraicCurve.Pic0 k X.functionField // n • x = 0} :=
    Equiv.subtypeEquivRight fun _ ↦ mem_tors
  exact (e₁.toEquiv.trans e₂).finite_iff.2 hfin

end Curve

end WeilConjectures.CurveTrace
end

end
