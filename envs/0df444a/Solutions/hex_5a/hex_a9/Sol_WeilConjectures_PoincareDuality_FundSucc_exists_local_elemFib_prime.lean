-- Prove2me | solution 1 for WeilConjectures.PoincareDuality.FundSucc.exists_local_elemFib_prime
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T18:37:21.624164+00:00
-- url     : https://prove2.me/submissions/7168c59a-485a-4d80-b932-a548461fa490

import Mathlib
import Theorems.hex_11.hex_ac.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_curveFibration_etale
import Theorems.hex_05.hex_18.Thm_WeilConjectures_PoincareDuality_FundSucc_exists_elemFib_of_etale
import Definitions.hex_bf.hex_01.Def_AlgebraicCurve_AdelicIndex
import Definitions.hex_3c.hex_0e.Def_AlgebraicCurve_Correspondence
import Definitions.hex_db.hex_4c.Def_AlgebraicCurve_CurveModel
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
import Definitions.hex_60.hex_ad.Def_AlgebraicCurve_IsCurveOver
import Definitions.hex_23.hex_31.Def_AlgebraicGeometry_ModulesProjPresentation
import Definitions.hex_94.hex_b3.Def_AlgebraicGeometry_SmoothProperCurveBase
import Definitions.hex_e9.hex_c1.Def_AlgebraicGeometry_TwoAffineOpenCover
import Definitions.hex_09.hex_ff.Def_FiniteFields_BettiNumbers
import Definitions.hex_9e.hex_0b.Def_ModularCurve_CanonicalDivisor
import Definitions.hex_af.hex_02.Def_WeilConjectures_projectiveSpace
import Definitions.hex_59.hex_68.Def_WeilConjectures_zetaFunction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.PoincareDuality.FundSucc.exists_local_elemFib_prime`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale

namespace WeilConjectures.PoincareDuality.FundSucc

open WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.P1Proper.ElemFib WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

variable (ℓ : ℕ) [Fact ℓ.Prime]

/-- Elementary fibrations locally on a smooth scheme -/
theorem _root_.solution {K : Type} [Field K] {V : Scheme.{0}} [IsReduced V]
    (f : V ⟶ Spec (.of K)) (d : ℕ) [SmoothOfRelativeDimension (d + 1) f] (v : V) :
    ∃ (W : Scheme.{0}) (h : W ⟶ V) (_ : IsOpenImmersion h) (B : Type) (_ : CommRing B)
      (_ : Algebra K B) (_ : Algebra.FiniteType K B) (D : ElemFibData B) (e : W ⟶ D.X)
      (u : W ⟶ Spec (.of (Polynomial B))) (q : Spec (.of B) ⟶ Spec (.of K)),
      IsOpenImmersion e ∧ Etale u ∧ IsAffine W ∧ v ∈ Set.range h ∧
        SmoothOfRelativeDimension d q ∧
        e ≫ D.f = u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : B →+* Polynomial B)) ∧
        e ≫ D.f ≫ q = h ≫ f ∧ e ≫ D.π = u ≫ P1.ιU B := by
  obtain ⟨W, h, hh, B, iB, iKB, iFT, u, q, hu, hW, hv, hq, hfac⟩ := exists_curveFibration_etale f d v
  have := hu
  have := hW
  have : IsReduced W := isReduced_of_isOpenImmersion h
  obtain ⟨D, e', he', hfe, hπ⟩ := exists_elemFib_of_etale K u
  exact ⟨W, h, hh, B, iB, iKB, iFT, D, e', u, q, he', hu, hW, hv, hq, hfe,
    by rw [reassoc_of% hfe, hfac], hπ⟩

section Rel

variable {B : Type} [CommRing B] (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X)
  [IsOpenImmersion e]

end Rel
end FundSucc
end PoincareDuality
end WeilConjectures
end

end
