-- Prove2me | solution 1 for WeilConjectures.Etale.finiteCorner_globalSections_HFinite
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T23:41:14.139287+00:00
-- url     : https://prove2.me/submissions/6a335bd6-2e9a-4456-8475-fec6297dc635

import Mathlib
import Definitions.hex_43.hex_77.Def_WeilConjectures_PoincareDuality_TraceFKChartTopGlobalSections
import Theorems.hex_af.hex_26.Thm_WeilConjectures_Etale_finiteCorner_exchange_eq_kappa
import Theorems.hex_57.hex_99.Thm_WeilConjectures_Etale_nativeFinite_kappa_higherGlobalSection_deg
import Theorems.hex_69.hex_d3.Thm_WeilConjectures_Etale_nativeFinite_kappa_higherGlobalSection_zero

set_option maxHeartbeats 400000

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.finiteCorner_globalSections_HFinite`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale
open WeilConjectures.TraceFormula.Additivity (LocallyProjective shriekEqIso)
open WeilConjectures.TraceFormula.Proj (derivedPush)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

local notation "Sp" => DerivedCategory.Plus.singleFunctor

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in

private theorem o4e8g_kappa
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (m : ℕ) (z : F.H m) :
    let SP := DerivedCategory.Plus.singleFunctor (SmallEtaleAbelianSheaf P) 0
    let H₂ := DerivedCategory.Plus.homologyFunctor (SmallEtaleAbelianSheaf S) ((m : ℕ) : ℤ)
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let a := rightDerivedPlusReadNatIso H m ≪≫
      (higherDirectImageRightDerivedNatIso (p ≫ q) m).symm
    let b := rightDerivedPlusReadNatIso G m ≪≫
      (higherDirectImageRightDerivedNatIso q m).symm
    let u := (rightDerivedExactNatIso Pp).hom.app (SP.obj F) ≫
      (exactPlusSingleNatIso Pp 0).hom.app F
    let α := (derivedPushCompositionNatIso p q).hom.app (SP.obj F) ≫
      (derivedPush q).map u
    let κ := a.inv.app F ≫ H₂.map α ≫ b.hom.app (Pp.obj F)
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    κ.hom.app (op (topEtale S))
      (higherGlobalSection (p ≫ q) m (extPrecompIso eP F m z)) =
    higherGlobalSection q m
      (extPrecompIso eQ (Pp.obj F) m ((HFiniteEquiv p F m).symm z)) := by
  cases m with
  | zero => exact nativeFinite_kappa_higherGlobalSection_zero p q R z
  | succ n => exact nativeFinite_kappa_higherGlobalSection_deg p q R n z

set_option backward.isDefEq.respectTransparency.types false in

/-- The finite corner read on global sections -/
theorem _root_.solution {K : Type} [Field K] [IsAlgClosed K] {U M P Y Q : Scheme.{0}}
    (ℓ : ℕ) [Fact ℓ.Prime] [TopologicalSpace.NoetherianSpace U]
    (i : U ⟶ M) [IsOpenImmersion i] [QuasiCompact i] (t : M ⟶ P) [IsOpenImmersion t]
    (p : P ⟶ Q) [IsFinite p] (hpP : LocallyProjective K p)
    (r : M ⟶ Y) [IsFinite r] (k : Y ⟶ Q) [IsOpenImmersion k] (q : Q ⟶ Spec (.of K)) [IsProper q]
    (hA : IsPullback t r p k) (j : U ⟶ P) [IsOpenImmersion j] (hit : i ≫ t = j)
    (p' : P ⟶ Spec (.of K)) [IsProper p'] (hpq : p ≫ q = p')
    [LocallyOfFiniteType (p' ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)))]
    [LocallyOfFiniteType (q ≫ Spec.map (CommRingCat.ofHom (algebraMap K K)))]
    [IsLocallyNoetherian (Spec (.of K))]
    (hp : LocallyProjective K p') (hq : LocallyProjective K q) (hr : LocallyProjective K r)
    (hfac : j ≫ p' = ((i ≫ r) ≫ k) ≫ q) (d : ℕ)
    (hd : ∀ s : Spec (.of K), topologicalKrullDim ↥((k ≫ q).base ⁻¹' {s}) ≤ d)
    (hS : IsUnit (ℓ : Γ(Spec (.of K), ⊤))) (ν : ℕ) :
    haveI : ∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
      fun x => finiteFirst_isLE_first ℓ i r x
    ∀ z : ((shriek j).obj ((CurveTr.Dsh ℓ U).obj ν)).H (2 * d),
    (terminalEvaluation (Spec (.of K))).map
        ((lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) j p' k q i r hp hq hr hfac d 0 ℓ
            hd hS (CurveTr.Dsh ℓ U) (constantLevelComplex_isLevel ℓ U)
            (fun x b => constantLevelShriek_isPrimary ℓ i r x b)).hom.app ν ≫
          (higherDirectImage q (2 * d)).map ((sq10Exchange i t r p k hA).app ((CurveTr.Dsh ℓ U).obj ν) ≫
            (smallEtalePushforward p).map ((shriekEqIso hit).hom.app ((CurveTr.Dsh ℓ U).obj ν))))
        ((cohomologyAsHigherSectionsNatIso p' (2 * d)).hom.app ((shriek j).obj ((CurveTr.Dsh ℓ U).obj ν)) z) =
    (cohomologyAsHigherSectionsNatIso q (2 * d)).hom.app
        ((smallEtalePushforward p).obj ((shriek j).obj ((CurveTr.Dsh ℓ U).obj ν)))
      ((HFiniteEquiv p ((shriek j).obj ((CurveTr.Dsh ℓ U).obj ν)) (2 * d)).symm z) := by
  subst hit hpq
  have : ∀ x, ((lerayShriekAb i r).obj ((CurveTr.Dsh ℓ U ⋙ Sp _ 0).obj x)).IsLE ((2 * 0 : ℕ) : ℤ) :=
    fun x => finiteFirst_isLE_first ℓ i r x
  have h0 : (shriekEqIso (rfl : i ≫ t = i ≫ t)).hom.app ((CurveTr.Dsh ℓ U).obj ν) = 𝟙 _ := rfl
  have hsq := finiteCorner_exchange_eq_kappa (Spec.map (CommRingCat.ofHom (algebraMap K K))) ℓ i t p hpP r k q hA
    hp hq hr hfac d hd hS ν
  have key : (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) (i ≫ t) (p ≫ q) k q i r hp hq hr
        hfac d 0 ℓ hd hS (CurveTr.Dsh ℓ U) (constantLevelComplex_isLevel ℓ U)
        (fun x b => constantLevelShriek_isPrimary ℓ i r x b)).hom.app ν ≫
      (higherDirectImage q (2 * d)).map ((sq10Exchange i t r p k hA).app ((CurveTr.Dsh ℓ U).obj ν) ≫
        (smallEtalePushforward p).map ((shriekEqIso (rfl : i ≫ t = i ≫ t)).hom.app ((CurveTr.Dsh ℓ U).obj ν))) =
      (lerayShriekCorner (Spec.map (CommRingCat.ofHom (algebraMap K K))) (i ≫ t) (p ≫ q) k q i r hp hq hr
        hfac d 0 ℓ hd hS (CurveTr.Dsh ℓ U) (constantLevelComplex_isLevel ℓ U)
        (fun x b => constantLevelShriek_isPrimary ℓ i r x b)).hom.app ν ≫
      (higherDirectImage q (2 * d)).map ((sq10Exchange i t r p k hA).app ((CurveTr.Dsh ℓ U).obj ν)) := by
    rw [h0, CategoryTheory.Functor.map_id]
    exact congrArg (_ ≫ ·) (congrArg _ (Category.comp_id _))
  intro z
  refine (congrArg (fun φ => (terminalEvaluation (Spec (.of K))).map φ
    ((cohomologyAsHigherSectionsNatIso (p ≫ q) (2 * d)).hom.app ((shriek (i ≫ t)).obj ((CurveTr.Dsh ℓ U).obj ν)) z))
    (key.trans hsq)).trans ?_
  exact o4e8g_kappa p q (injectiveResolution _) (2 * d) z

end WeilConjectures.Etale
end

end
