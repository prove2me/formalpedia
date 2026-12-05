-- Prove2me | solution 1 for WeilConjectures.TraceFormula.Finiteness.exists_e0_chart
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T22:04:10.650463+00:00
-- url     : https://prove2.me/submissions/ba376109-24f8-4963-8d06-f783ab71e1ea

import Mathlib
import Definitions.hex_4b.hex_a4.Def_WeilConjectures_TraceFormula_FinitenessNormalNagataHeavy
import Definitions.hex_3c.hex_f3.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy1
import Definitions.hex_6e.hex_fa.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy3
import Definitions.hex_2c.hex_d5.Def_WeilConjectures_TraceFormula_FinitenessRadGenAssemblyHeavy4
import Theorems.hex_ef.hex_fe.Thm_WeilConjectures_TraceFormula_Finiteness_exists_frob_descent
import Theorems.hex_d9.hex_f7.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isIntegral_CL
import Theorems.hex_e3.hex_0c.Thm_WeilConjectures_TraceFormula_Finiteness_exists_isIntegral_theta0
import Theorems.hex_6a.hex_c7.Thm_WeilConjectures_TraceFormula_Finiteness_isAffine_QB
import Theorems.hex_ed.hex_c4.Thm_WeilConjectures_TraceFormula_Finiteness_isDomain_CL
import Theorems.hex_cb.hex_e6.Thm_WeilConjectures_TraceFormula_Finiteness_isIntegral_U_primeB

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.TraceFormula.Finiteness.exists_e0_chart`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.TraceFormula.Finiteness

open WeilConjectures.Etale WeilConjectures.ProjLine

set_option backward.isDefEq.respectTransparency.types false

section ChartG1

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [IsDomain B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B'] (K' : Type) [Field K'] [Algebra B' K'] [IsFractionRing B' K']

end ChartG1

section EtaleQuot

variable {R' K' N : Type} [CommRing R'] [IsDomain R'] [IsNoetherianRing R'] [Field K']
  [Algebra R' K'] [IsFractionRing R' K'] [CommRing N] [Algebra R'[X] N] [Algebra R' N]
  [IsScalarTower R' R'[X] N] [Algebra.FiniteType R' N]

end EtaleQuot

section ChartG2

variable {A : Type} [CommRing A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p]

variable (i j : Fin 2) (hij : i ≠ j)
  (B0 : Type) [CommRing B0] [Algebra A B0] [IsAffine (QB i0 p i j hij B0)]
  (B' : Type) [CommRing B'] [IsDomain B'] [Algebra B0 B'] [Algebra A B'] [IsScalarTower A B0 B']
  [IsNoetherianRing B'] (K' : Type) [Field K'] [Algebra B' K'] [IsFractionRing B' K']

end ChartG2

section GenEtale

variable (B0 : Type) [CommRing B0] [IsDomain B0] (e : ℕ) (C0 : Type) [CommRing C0]
  [Algebra B0[X] C0]

end GenEtale

section FinalChart

attribute [local instance] ULift.algebra' Polynomial.algebra WeilConjectures.TraceFormula.Finiteness.algPolyMap WeilConjectures.TraceFormula.Finiteness.algC0

variable (K : Type) [Field K] [PerfectField K] {A : Type} [CommRing A] [IsDomain A] [Algebra K A]
  [Algebra.FiniteType K A] {D0 : Scheme.{0}} (i0 : D0 ⟶ P1 A) [IsClosedImmersion i0]
  {U' : Scheme.{0}} (p : U' ⟶ (openCompl i0).toScheme) [IsFinite p] [Etale p] [IsIntegral U']

/-- Generic goodness on one chart after a high Frobenius twist -/
theorem _root_.solution (i j : Fin 2) (hij : i ≠ j) {a : A} (ha : a ≠ 0)
    [IsIntegrallyClosed (Localization.Away a)] (g : A[X])
    (hg : ∀ (B : Type) [CommRing B] [Algebra A B], IsUnit (algebraMap A B a) →
      (chartι (ULift.{0} ℤ) B i j hij) ⁻¹' Set.range (jB i0 B) =
        {x | g.map (algebraMap A B) ∉ x.asIdeal}) :
    ∃ e0 : ℕ, ∀ e ≥ e0,
      (∀ x : XB i0 p (radicialDataFrob K A ha e).A',
        πB i0 p _ x ∈ Set.range (cB i j hij (radicialDataFrob K A ha e).A') →
        ((hB i0 p _).base x).asIdeal = ⊥ →
        ∃ V : (XB i0 p (radicialDataFrob K A ha e).A').Opens, x ∈ V ∧
          SmoothOfRelativeDimension 1 (V.ι ≫ hB i0 p _)) ∧
      (∀ z : ZB i0 p (radicialDataFrob K A ha e).A',
        πB i0 p _ (iZB i0 p _ z) ∈ Set.range (cB i j hij (radicialDataFrob K A ha e).A') →
        ((iZB i0 p _ ≫ hB i0 p _).base z).asIdeal = ⊥ →
        ∃ V : (ZB i0 p (radicialDataFrob K A ha e).A').Opens, z ∈ V ∧
          Etale (V.ι ≫ iZB i0 p _ ≫ hB i0 p _)) := by
  have : IsDomain (Localization.Away a) := isDomain_away A ha
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsNoetherianRing (Localization.Away a) :=
    IsLocalization.isNoetherianRing (Submonoid.powers a) _ inferInstance
  have hgB0 := hg (Localization.Away a) (IsLocalization.Away.algebraMap_isUnit a)
  have : IsAffine (QB i0 p i j hij (Localization.Away a)) := isAffine_QB i0 p i j hij _ _ hgB0
  have hgB' : ∀ e, (cB i j hij (radicialDataFrob K A ha e).A') ⁻¹'
      Set.range (jB i0 (radicialDataFrob K A ha e).A') =
      {x | (g.map (algebraMap A (Localization.Away a))).map
        (algebraMap (Localization.Away a) (radicialDataFrob K A ha e).A') ∉ x.asIdeal} :=
    fun e ↦ by
      rw [Polynomial.map_map, ← IsScalarTower.algebraMap_eq]
      refine hg _ ?_
      rw [IsScalarTower.algebraMap_apply A (Localization.Away a)]
      exact (IsLocalization.Away.algebraMap_isUnit a).map _
  by_cases hQ : Nonempty (QB i0 p i j hij (Localization.Away a))
  swap
  · refine ⟨0, fun e _ ↦ ⟨fun x hx _ ↦ (hQ ?_).elim, fun z hz _ ↦ (hQ ?_).elim⟩⟩
    · exact nonempty_QB_of_mem i0 p i j hij _ _ _ (hgB' e) x hx
    · exact nonempty_QB_of_mem i0 p i j hij _ _ _ (hgB' e) _ hz
  have : AlgebraicGeometry.IsIntegral (U'B i0 p (Localization.Away a)) :=
    isIntegral_U'B_away i0 p ha
  have : IsDomain (C0 i0 p i j hij (Localization.Away a)) := isDomain_C0 i0 p i j hij _
  have : Algebra.Etale (Localization.Away a)[X] (C0 i0 p i j hij (Localization.Away a)) :=
    RingHom.etale_algebraMap.mp (etale_theta0 i0 p i j hij _)
  set g0 := g.map (algebraMap A (Localization.Away a))
  have hu : IsUnit (algebraMap (Localization.Away a)[X] (C0 i0 p i j hij (Localization.Away a))
      g0) := isUnit_theta0 i0 p i j hij _ g0 hgB0
  have hi := exists_isIntegral_theta0 i0 p i j hij _ g0 hgB0
  have : Algebra.Smooth (FractionRing (Localization.Away a))
      (CL (Localization.Away a) (C0 i0 p i j hij (Localization.Away a))) := smooth_CL _ _
  have : IsDomain (CL (Localization.Away a) (C0 i0 p i j hij (Localization.Away a))) :=
    isDomain_CL _ _
  obtain ⟨e0, he0⟩ := exists_frob_descent (FractionRing (Localization.Away a))
    (CL (Localization.Away a) (C0 i0 p i j hij (Localization.Away a)))
    (gL (Localization.Away a) g0) (isUnit_gL _ _ g0 hu) (exists_isIntegral_CL _ _ g0 hi)
  refine ⟨e0, fun e he ↦ ?_⟩
  obtain ⟨hsmD, hetD⟩ := he0 e he
  letI : Algebra (radicialDataFrob K A ha e).A' (FrobTw (FractionRing (Localization.Away a)) e) :=
    algFrobFrac (Localization.Away a) e
  have : IsFractionRing (radicialDataFrob K A ha e).A'
      (FrobTw (FractionRing (Localization.Away a)) e) :=
    inferInstanceAs (IsFractionRing (FrobTw (Localization.Away a) e) _)
  have : IsReduced (U'B i0 p (radicialDataFrob K A ha e).A') := isReduced_U'B i0 p _
  have hπ : IsFinite (πB i0 p (radicialDataFrob K A ha e).A') :=
    normalizationFiniteHyp K _ (pB i0 p _ ≫ jB i0 _)
  have hU := WeilConjectures.TraceFormula.Finiteness.isIntegral_U_primeB i0 p ha (radicialDataFrob K A ha e)
  have hsm : Algebra.Smooth (FrobTw (FractionRing (Localization.Away a)) e)
      ((FrobTw (FractionRing (Localization.Away a)) e)[X] ⊗[(radicialDataFrob K A ha e).A'[X]]
        integralClosure (radicialDataFrob K A ha e).A'[X]
          ((radicialDataFrob K A ha e).A'[X] ⊗[(Localization.Away a)[X]]
            C0 i0 p i j hij (Localization.Away a))) :=
    smooth_gen (Localization.Away a) e (C0 i0 p i j hij (Localization.Away a)) hsmD
  have het : Algebra.FormallyEtale (FrobTw (FractionRing (Localization.Away a)) e)
      (((FrobTw (FractionRing (Localization.Away a)) e)[X] ⊗[(radicialDataFrob K A ha e).A'[X]]
        integralClosure (radicialDataFrob K A ha e).A'[X]
          ((radicialDataFrob K A ha e).A'[X] ⊗[(Localization.Away a)[X]]
            C0 i0 p i j hij (Localization.Away a))) ⧸
        genBoundary (FrobTw (FractionRing (Localization.Away a)) e)
          (N := integralClosure (radicialDataFrob K A ha e).A'[X]
            ((radicialDataFrob K A ha e).A'[X] ⊗[(Localization.Away a)[X]]
              C0 i0 p i j hij (Localization.Away a)))
          (g0.map (algebraMap (Localization.Away a) (radicialDataFrob K A ha e).A'))) :=
    etale_gen (Localization.Away a) e (C0 i0 p i j hij (Localization.Away a)) g0 hetD
  have : IsScalarTower A (Localization.Away a) (radicialDataFrob K A ha e).A' :=
    (radicialDataFrob K A ha e).tower
  refine ⟨fun x hx hgen ↦ ?_, fun z hz hgen ↦ ?_⟩
  · exact smoothOfRelDim_chart i0 p i j hij (Localization.Away a) (radicialDataFrob K A ha e).A'
      (FrobTw (FractionRing (Localization.Away a)) e) _ (hgB' e) g0 hu hi hπ hU hsm x hx hgen
  · exact etale_boundary_chart i0 p i j hij (Localization.Away a) (radicialDataFrob K A ha e).A'
      (FrobTw (FractionRing (Localization.Away a)) e) _ (hgB' e) hπ het z hz hgen

end FinalChart

end WeilConjectures.TraceFormula.Finiteness
end

end
