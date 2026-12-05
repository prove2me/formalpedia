-- Prove2me | solution 1 for WeilConjectures.Etale.nativeFinite_kappa_higherGlobalSection_zero
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:23:44.072015+00:00
-- url     : https://prove2.me/submissions/e2aaeb2b-ae7b-46ba-9072-54fc70ee0783

import Mathlib
import Definitions.hex_05.hex_99.Def_WeilConjectures_Etale_NativeFiniteKappaHigherGlobalSectionDegDefs
import Definitions.hex_fa.hex_1f.Def_WeilConjectures_PoincareDuality_TraceFKSingleZeroCoefficientTransport
import Theorems.hex_84.hex_12.Thm_WeilConjectures_PoincareDuality_TraceFK_sheafIso_section_square_cancel
import Theorems.hex_e3.hex_1d.Thm_WeilConjectures_Etale_HFiniteEquiv_symm_mk0
import Theorems.hex_37.hex_6d.Thm_WeilConjectures_Etale_higherGlobalSection_zero_class0
import Theorems.hex_be.hex_55.Thm_WeilConjectures_Etale_nativeFinite_Gamma_class0_action
import Theorems.hex_76.hex_60.Thm_WeilConjectures_Etale_nativeFinite_kappa_homology_action_zero

attribute [local instance] WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteGammaCocycle WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteKappaGlobalSection WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteKappaHomologyAction

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nativeFinite_kappa_higherGlobalSection_zero`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale DerivedCategory HomologicalComplex Opposite
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)

open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- The composite $\kappa$ on global sections in degree $0$ -/
theorem _root_.solution
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (z : F.H 0) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let H₂ := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((0 : ℕ) : ℤ)
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let a := rightDerivedPlusReadNatIso H 0 ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) 0).symm
    let b := rightDerivedPlusReadNatIso G 0 ≪≫
      (higherDirectImageRightDerivedNatIso q 0).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u
    let κ := a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    κ.hom.app (op (topEtale S))
      (higherGlobalSection (p ≫ q) 0 (extPrecompIso eP F 0 z)) =
    higherGlobalSection q 0
      (extPrecompIso eQ (Pp.obj F) 0 ((HFiniteEquiv p F 0).symm z)) := by
  intro SP H₂ Pp G H a b u α κ eP eQ
  let LR := resolutionPlus R
  let J := exactMappedInjectiveResolution Pp R
  let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
    ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
  let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
  let w := γ ≫ G.mapCochainComplexPlus.map d.inv
  let tH := (pushHomologyExtendNatIsoReadback H 0).app R.cocomplex
  let tG := (pushHomologyExtendNatIsoReadback G 0).app J.cocomplex
  let Γ := tH.inv ≫ homologyMap w.hom ((0 : ℕ) : ℤ) ≫ tG.hom
  obtain ⟨φ, rfl⟩ := (Ext.mk₀_bijective _ _).2 z
  have hk := nativeFinite_kappa_homology_action_zero p q R
  refine sheafIso_section_square_cancel κ (o4e8e0 (p ≫ q) R) (o4e8e0 q J) Γ hk (topEtale S) _ _ ?_
  rw [WeilConjectures.Etale.HFiniteEquiv_symm_mk0 p φ]
  have hl := higherGlobalSection_zero_class0 (p ≫ q) R φ
  have hr := higherGlobalSection_zero_class0 q J
    (betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map φ)
  have hc := nativeFinite_Gamma_class0_action p q R (φ ≫ R.ι.f 0) (by simp)
  dsimp only at hl hr hc
  rw [hl, hr]
  have hJι : Pp.map (R.ι.f 0) = J.ι.f 0 := by
    change Pp.map (R.ι.f 0) =
      ((singleMapHomologicalComplex Pp (.up ℕ) 0).inv.app F).f 0 ≫ Pp.map (R.ι.f 0)
    have h := singleZero_coefficient_transport Pp F (Y := J.cocomplex.X 0) (Pp.map (R.ι.f 0))
    erw [CochainComplex.single₀ObjXSelf, Iso.refl_inv, Category.id_comp] at h
    exact h.symm
  have ec : ∀ (c₁ c₂ : freeSheaf (smallEtaleSiteTopology Q) ((smallEtaleBaseChange q).obj (topEtale S)) ⟶
      J.cocomplex.X 0) (h₁ : c₁ ≫ J.cocomplex.d 0 1 = 0) (h₂ : c₂ ≫ J.cocomplex.d 0 1 = 0), c₁ = c₂ →
      o4e8class0 (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J c₁ h₁ =
        o4e8class0 (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J c₂ h₂ := by
    rintro _ _ _ _ rfl
    rfl
  refine hc.trans (ec _ _ _ _ ?_)
  rw [← hJι, Pp.map_comp]
  simp only [Category.assoc]

end WeilConjectures.Etale
end

end
