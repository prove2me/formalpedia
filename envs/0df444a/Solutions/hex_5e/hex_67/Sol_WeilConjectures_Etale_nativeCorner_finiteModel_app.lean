-- Prove2me | solution 1 for WeilConjectures.Etale.nativeCorner_finiteModel_app
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T00:29:14.127758+00:00
-- url     : https://prove2.me/submissions/0db06322-2382-4960-8433-a7e7bc7d6c88

import Mathlib
import Definitions.hex_68.hex_fc.Def_WeilConjectures_Etale_NativeCornerFiniteModelAppDefs
import Definitions.hex_f3.hex_af.Def_WeilConjectures_PoincareDuality_TraceFKFiniteLerayTruncationZeroHeavy
import Theorems.hex_26.hex_58.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_eq_shriekCorner
import Theorems.hex_10.hex_09.Thm_WeilConjectures_Etale_lerayProjectiveEdgeNatIso_app
import Theorems.hex_73.hex_78.Thm_WeilConjectures_Etale_lerayShriekCorner_app

attribute [local instance] WeilConjectures.Etale.sq10bShriekLimits

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nativeCorner_finiteModel_app`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Hp" => DerivedCategory.Plus.homologyFunctor
local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency.types false in

/-- Components of the native corner of the finite model -/
theorem _root_.solution {K : Type} [Field K] [PerfectField K] (A : Type) [CommRing A]
    [Algebra K A] (ℓ : ℕ) [Fact ℓ.Prime] {U M P : Scheme.{0}} [TopologicalSpace.NoetherianSpace U]
    (i : U ⟶ M) [IsOpenImmersion i] (t : M ⟶ P) [IsOpenImmersion t] (p : P ⟶ P1 A) [IsFinite p]
    (r : M ⟶ Spec (.of (Polynomial A))) [IsFinite r]
    [LocallyOfFiniteType ((p ≫ P1.π A) ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (P1.π A ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (Polynomial A)))]
    (hp : LocallyProjective K (p ≫ P1.π A)) (hπ : LocallyProjective K (P1.π A)) (hr : LocallyProjective K r)
    (hfac : (i ≫ t) ≫ (p ≫ P1.π A) = ((i ≫ r) ≫ P1.ιU A) ≫ P1.π A)
    (hd : ∀ s : Spec (.of A), topologicalKrullDim ↥((P1.ιU A ≫ P1.π A).base ⁻¹' {s}) ≤ 1)
    (he : ∀ y : Spec (.of (Polynomial A)), topologicalKrullDim ↥((i ≫ r).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(Spec (.of (Polynomial A)), ⊤))) (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤))) (ν : ℕ) :
    letI : ∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
      fun x ↦ finiteShriek_isLE i r ((CurveTr.Dsh ℓ U).obj x)
    letI : ∀ x, (((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r).obj x).IsLE ((2 * 0 : ℕ) : ℤ) :=
      fun x ↦ finiteShriek_isLE i r ((CurveTr.Dsh ℓ U).obj x)
    (lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) (i ≫ t) (p ≫ P1.π A) (P1.ιU A)
        (P1.π A) i r hp hπ hr hfac 1 0 ℓ hd he hY hS).hom.app ν =
      (shriekHigherNatIso (i ≫ t) (p ≫ P1.π A) (2 * (1 + 0))).inv.app ((CurveTr.Dsh ℓ U).obj ν) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf (Spec (.of A))) n).obj
        ((lerayShriekAb (i ≫ t) (p ≫ P1.π A)).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν)))
        (by norm_num : (((2 * (1 + 0) : ℕ) : ℤ)) = ((2 * 0 : ℕ) : ℤ) + 2 * ((1 : ℕ) : ℤ))) ≫
      (Hp _ (((2 * 0 : ℕ) : ℤ) + 2 * ((1 : ℕ) : ℤ))).map
        ((lerayProjectiveCompositionNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) (i ≫ t) (p ≫ P1.π A)
          (P1.ιU A) (P1.π A) i r hp hπ hr hfac (CurveTr.Dsh ℓ U ⋙ Sp _ 0)
          (constantLevelComplex_isLevel ℓ U)).hom.app ν) ≫
      (lerayShriekTopReadNatIso (P1.ιU A) (P1.π A) hπ 1 ℓ hd hS ((CurveTr.Dsh ℓ U ⋙ Sp _ 0) ⋙ lerayShriekAb i r)
        (2 * 0) (fun x a => constantLevelShriek_isPrimary ℓ i r x a)).hom.app ν ≫
      (derivedPush (P1.π A) ⋙ Hp _ (2 * ((1 : ℕ) : ℤ))).map ((exactPlusSingleNatIso (shriek (P1.ιU A)) 0).inv.app
        ((Hp _ ((2 * 0 : ℕ) : ℤ)).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν)))) ≫
      eqToHom (congrArg (fun n ↦ (Hp (SmallEtaleAbelianSheaf (Spec (.of A))) n).obj ((derivedPush (P1.π A)).obj
          ((WeilConjectures.TraceFormula.Additivity.pullPlus (shriek (P1.ιU A))).obj ((Sp _ 0).obj
            ((Hp _ ((2 * 0 : ℕ) : ℤ)).obj ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj ν)))))))
        (by norm_num : 2 * ((1 : ℕ) : ℤ) = ((2 * 1 : ℕ) : ℤ))) ≫
      (derivedShriekHigher (P1.ιU A) (P1.π A) ((2 * 1 : ℕ) : ℤ)).map
        ((shriekHigherNatIso i r (2 * 0)).hom.app ((CurveTr.Dsh ℓ U).obj ν)) ≫
      (shriekHigherNatIso (P1.ιU A) (P1.π A) (2 * 1)).hom.app
        ((RfShriek.higher i r (2 * 0)).obj ((CurveTr.Dsh ℓ U).obj ν)) := by
  haveI : ∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x ↦ finiteShriek_isLE i r ((CurveTr.Dsh ℓ U).obj x)
  rw [lerayNativeLevelsNatIso_eq_shriekCorner, lerayShriekCorner_app, lerayProjectiveEdgeNatIso_app,
    Category.assoc]

end WeilConjectures.Etale
end

end
