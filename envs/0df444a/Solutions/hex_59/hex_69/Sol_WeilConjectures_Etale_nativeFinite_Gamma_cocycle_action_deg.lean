-- Prove2me | solution 1 for WeilConjectures.Etale.nativeFinite_Gamma_cocycle_action_deg
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T08:11:56.106309+00:00
-- url     : https://prove2.me/submissions/95efd6d5-e15e-4c43-a7fc-5747a0151de2

import Mathlib
import Definitions.hex_cf.hex_75.Def_WeilConjectures_Etale_NativeFiniteGammaCocycleActionDegDefs
import Theorems.hex_67.hex_b4.Thm_WeilConjectures_PoincareDuality_TraceFK_trFree_terminal_transfer
import Theorems.hex_ec.hex_e4.Thm_WeilConjectures_Etale_nativeFinite_Gamma_eq_homologyMap_deg

attribute [local instance] WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteGammaCocycle WeilConjectures.Etale.preservesInjectivePushforwardNativeFiniteGammaHomology

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.nativeFinite_Gamma_cocycle_action_deg`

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
open WeilConjectures.TraceFormula.Additivity (gammaPlus)
open WeilConjectures.CurveTrace (exactMappedInjectiveResolution exactMappedInjectiveResolutionCochainIso)
open WeilConjectures.HigherDirectImage.Curve (bcTopIsTerminal)
open WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

attribute [local instance] WeilConjectures.Etale.hasDerivedCategorySmallEtale

/-- Action of the comparison $\Gamma$ on a cocycle in degree $n+1$ -/
theorem _root_.solution
    {P Q S : Scheme.{0}} (p : P ⟶ Q) [IsFinite p] (q : Q ⟶ S)
    {F : SmallEtaleAbelianSheaf P} (R : InjectiveResolution F) (n : ℕ)
    (c : const P (AddCommGrpCat.of (ULift.{1} ℤ)) ⟶ R.cocomplex.X (n + 1))
    (hc : c ≫ R.cocomplex.d (n + 1) (n + 2) = 0) :
    let Pp := smallEtalePushforward p
    let G := smallEtalePushforward q
    let H := smallEtalePushforward (p ≫ q)
    let LR := resolutionPlus R
    let J := exactMappedInjectiveResolution Pp R
    let d : resolutionPlus J ≅ Pp.mapCochainComplexPlus.obj LR :=
      ObjectProperty.isoMk _ (exactMappedInjectiveResolutionCochainIso Pp R)
    let γ := gammaPlus Pp (smallEtalePushforwardComp p q).inv LR
    let w := γ ≫ G.mapCochainComplexPlus.map d.inv
    let tH := (pushHomologyExtendNatIsoReadback H (n + 1)).app R.cocomplex
    let tG := (pushHomologyExtendNatIsoReadback G (n + 1)).app J.cocomplex
    let Γ := tH.inv ≫ homologyMap w.hom ((n + 1 : ℕ) : ℤ) ≫ tG.hom
    let eP := freeSheafTerminalIso (smallEtaleSiteTopology P) (termIsTerminal P)
    let eQ := freeSheafTerminalIso (smallEtaleSiteTopology Q) (termIsTerminal Q)
    let aP := (freeSheafFunctor (smallEtaleSiteTopology P)).mapIso
      ((bcTopIsTerminal (p ≫ q)).uniqueUpToIso (termIsTerminal P))
    let aQ := (freeSheafFunctor (smallEtaleSiteTopology Q)).mapIso
      ((bcTopIsTerminal q).uniqueUpToIso (termIsTerminal Q))
    let cS := aP.hom ≫ eP.hom ≫ c
    let hcS : cS ≫ R.cocomplex.d (n + 1) (n + 2) = 0 := by
      simp only [cS, Category.assoc, hc, comp_zero]
    let cQ := aQ.hom ≫ eQ.hom ≫ betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c
    let hcQ : cQ ≫ J.cocomplex.d (n + 1) (n + 2) = 0 := by
      change (aQ.hom ≫ eQ.hom ≫ betaConst p (AddCommGrpCat.of (ULift.{1} ℤ)) ≫ Pp.map c) ≫
        Pp.map (R.cocomplex.d (n + 1) (n + 2)) = 0
      simp only [Category.assoc, ← CategoryTheory.Functor.map_comp, hc,
        Functor.map_zero, comp_zero]
    Γ.hom.app (op (topEtale S))
      (cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) R n cS hcS) =
    cocycleClass (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J n cQ hcQ := by
  intro Pp G H LR J d γ w tH tG Γ eP eQ aP aQ cS hcS cQ hcQ
  let C₀ := pushCx (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) R
  let C₁ := pushCx (smallEtaleSiteTopology S) (smallEtaleBaseChange q) J
  let m : C₀ ⟶ C₁ :=
    (NatTrans.mapHomologicalComplex (smallEtalePushforwardComp p q).inv (.up ℕ)).app R.cocomplex
  have hΓ := nativeFinite_Gamma_eq_homologyMap_deg p q R (n + 1)
  change Γ = homologyMap m (n + 1) at hΓ
  have hrep := trFree_terminal_transfer p q (R.cocomplex.X (n + 1)) c
  change trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange (p ≫ q)) (topEtale S) _ cS ≫
      m.f (n + 1) = trFree (smallEtaleSiteTopology S) (smallEtaleBaseChange q) (topEtale S) _ cQ at hrep
  rw [hΓ, cocycleClass, cocycleClass]
  erw [← homFreeSheafEquiv_comp, Category.assoc,
    HomologicalComplex.homologyπ_naturality, HomologicalComplex.liftCycles_comp_cyclesMap_assoc]
  congr 1
  have ec : ∀ (u v : freeSheaf (smallEtaleSiteTopology S) (topEtale S) ⟶ C₁.X (n + 1))
      (hu : u ≫ C₁.d (n + 1) (n + 2) = 0) (hv : v ≫ C₁.d (n + 1) (n + 2) = 0), u = v →
      C₁.liftCycles u (n + 2) (by simp) hu = C₁.liftCycles v (n + 2) (by simp) hv := by
    rintro _ _ _ _ rfl
    rfl
  exact congrArg (· ≫ C₁.homologyπ (n + 1)) (ec _ _ _ _ hrep)

end WeilConjectures.Etale
end

end
