-- Prove2me | solution 1 for WeilConjectures.Etale.etaleChartAt_level_read_of_finiteType
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:27:40.135924+00:00
-- url     : https://prove2.me/submissions/e77a848f-85f1-445d-80b9-72b205415429

import Mathlib
import Definitions.hex_bb.hex_b4.Def_WeilConjectures_Etale_EtaleChartAtHeavy
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.etaleChartAt_level_read_of_finiteType`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Level reading of the étale side of a chart over a finitely generated algebra -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A A' : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (e : ℕ)
    (u : Spec (.of A') ⟶ Spec (.of A)) [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    (m : Model u) [IsFinite m.p] (hm : LocallyProjective K m.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A')))))
    (hC' : LocallyProjective K C'.p)
    {f : Spec (.of (MvPolynomial (Fin e) A')) ⟶ Spec (.of A)}
    (hf : Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin e) A'))) ≫ u = f)
    (c : Model f) (hc : LocallyProjective K c.p)
    [TopologicalSpace.NoetherianSpace (Spec (.of (MvPolynomial (Fin e) A')))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of A'))]
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (m.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    (hfac : c.j ≫ c.p = ((C'.j ≫ C'.p) ≫ m.j) ≫ m.p)
    (hdm : ∀ s : Spec (.of A), topologicalKrullDim ↥((m.j ≫ m.p).base ⁻¹' {s}) ≤ (0 : ℕ))
    (hdC : ∀ y : Spec (.of A'), topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {y}) ≤ e)
    (hY : IsUnit (ℓ : Γ(Spec (.of A'), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)))
    [∀ x, ((lerayShriekAb C'.j C'.p).obj
      ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ Sp _ 0).obj x)).IsLE ((2 * e : ℕ) : ℤ)]
    (ν : ℕ) :
    (etaleChartAt ℓ hℓ A A' e u m hm C' hC' hf c hc).app ν =
      eqToHom (by rw [Nat.zero_add] :
          (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ higher c (2 * e)).obj ν =
            (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ RfShriek.higher c.j c.p (2 * (0 + e))).obj ν) ≫
        (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p m.j m.p C'.j C'.p hc hm hC'
          hfac 0 e ℓ hdm hS (CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))))
          (constantLevelComplex_isLevel ℓ _)
          (fun x b => constantLevelShriek_isPrimary ℓ C'.j C'.p x b)).hom.app ν ≫
        (RfShriek.higher m.j m.p (2 * 0)).map ((relativeAffineSpaceTop ℓ hℓ A' e C' hC').hom.app ν) ≫
        ((qfTraceConst m).app ((CurveTr.Lseq ℓ).obj ν) :
          (RfShriek.higher m.j m.p (2 * 0)).obj ((CurveTr.Dsh ℓ (Spec (.of A'))).obj ν) ⟶
            (CurveTr.Dsh ℓ (Spec (.of A))).obj ν) := by
  have h1 : etaleChartAt ℓ hℓ A A' e u m hm C' hC' hf c hc =
      eqToHom (by rw [Nat.zero_add]) ≫
        ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p m.j m.p C'.j C'.p
            hc hm hC' hfac 0 e ℓ hdm hdC hY hS :
            CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ RfShriek.higher c.j c.p (2 * (0 + e)) ≅
              CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin e) A'))) ⋙ higher C' (2 * e) ⋙ higher m (2 * 0)).hom ≫
          (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (relativeAffineSpaceTop ℓ hℓ A' e C' hC').hom (higher m (2 * 0)) ≫
          (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst m)) := rfl
  rw [h1, lerayNativeLevelsNatIso_eq_shriekCorner]
  simp only [NatTrans.comp_app, eqToHom_app, Functor.associator_inv_app, Functor.associator_hom_app,
    Functor.whiskerRight_app, Functor.whiskerLeft_app, Category.id_comp]

end WeilConjectures.Etale
end

end
