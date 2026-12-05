-- Prove2me | solution 1 for WeilConjectures.Etale.affineLineChartTrace_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:06:04.387179+00:00
-- url     : https://prove2.me/submissions/e0d942a2-d47b-4f44-81bd-72529bd821d3

import Mathlib
import Definitions.hex_68.hex_1e.Def_WeilConjectures_Etale_AffineLineChartLerayIsoHeavy3
import Theorems.hex_b3.hex_35.Thm_WeilConjectures_Etale_RST310_trace_bc
import Theorems.hex_94.hex_37.Thm_WeilConjectures_Etale_higherShriekBaseChange_naturality
import Theorems.hex_b3.hex_6d.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_baseChange
import Theorems.hex_ff.hex_2e.Thm_WeilConjectures_Etale_qfTraceConstLevels_baseChange
import Theorems.hex_c1.hex_ee.Thm_WeilConjectures_Etale_RST310_affineLine_fibre_dim_le_one

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.affineLineChartTrace_baseChange`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale
open WeilConjectures.Etale WeilConjectures.ProjLine
open WeilConjectures.TraceFormula.Additivity (LocallyProjective)
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.TraceFK

namespace WeilConjectures.Etale

namespace RST310

private theorem chart_abstract {𝒞 𝒟 ℰ : Type*} [Category* 𝒞] [Category* 𝒟] [Category* ℰ]
    (V : 𝒞 ⥤ 𝒟) (R' : ℰ ⥤ 𝒟) {c0 c1 c2 c3 : 𝒞} {d0 d3 : 𝒟} {e0 e1 e2 e3 : ℰ}
    {E : c0 ⟶ c1} {Rτ : c1 ⟶ c2} {T : c2 ⟶ c3} {cS : V.obj c3 ⟶ d3}
    {a1 : V.obj c1 ⟶ R'.obj e0} {a2 : V.obj c2 ⟶ R'.obj e1}
    {La : e0 ⟶ e2} {vτ : e0 ⟶ e1} {cY : e1 ⟶ e3} {τ' : e2 ⟶ e3}
    {Lc : V.obj c0 ⟶ d0} {E' : d0 ⟶ R'.obj e2} {T' : R'.obj e3 ⟶ d3}
    (hE5 : V.map E ≫ a1 ≫ R'.map La = Lc ≫ E') (hNat : V.map Rτ ≫ a2 = a1 ≫ R'.map vτ)
    (hT : vτ ≫ cY = La ≫ τ') (hB7 : V.map T ≫ cS = (a2 ≫ R'.map cY) ≫ T') :
    V.map (E ≫ Rτ ≫ T) ≫ cS = Lc ≫ E' ≫ R'.map τ' ≫ T' := by
  have h2 : R'.map vτ ≫ R'.map cY = R'.map La ≫ R'.map τ' := by
    rw [← R'.map_comp, hT, R'.map_comp]
  rw [V.map_comp, V.map_comp]
  simp only [Category.assoc]
  rw [hB7]
  simp only [Category.assoc]
  rw [reassoc_of% hNat, reassoc_of% h2, reassoc_of% hE5]

private def degZero (ℓ : ℕ) [Fact ℓ.Prime] {U Y : Scheme.{0}} {u : U ⟶ Y} [Flat u]
    [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p] :
    CurveTr.Dsh ℓ U ⋙ higher a 0 ⟶ CurveTr.Dsh ℓ Y :=
  (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (CurveTr.Lseq ℓ) (qfTraceConst a)

private theorem degZero_app (ℓ : ℕ) [Fact ℓ.Prime] {U Y : Scheme.{0}} {u : U ⟶ Y} [Flat u]
    [LocallyOfFinitePresentation u] (a : Model u) [IsFinite a.p] (ν : ℕ) :
    (degZero ℓ a).app ν = (qfTraceConst a).app ((CurveTr.Lseq ℓ).obj ν) := by
  simp [degZero]

private theorem hq_of (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] : LocallyProjective K (P1.π A) := by
  simpa only [Iso.refl_hom, Category.comp_id] using
    WeilConjectures.TraceFormula.Glue.locallyProjective_P1_π_comp K A (Iso.refl (Spec (.of A)))

private theorem hr_of (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A]
    [Algebra.FiniteType K A] {X : Scheme.{0}} {u : X ⟶ Spec (.of (Polynomial A))}
    (c : Model u) [IsFinite c.p] : LocallyProjective K c.p := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsIso (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial A) 0) := by
    rw [WeilConjectures.TraceFormula.Additivity.PN.toSpec_eq_π]; infer_instance
  obtain ⟨m, ιZ, hZ, hZπ⟩ := WeilConjectures.PoincareDuality.FundSucc.exists_closedImmersion_PN_of_finite
    (𝟙 (Spec (.of (Polynomial A)))) c.p 0
    (inv (WeilConjectures.TraceFormula.Additivity.PN.toSpec (Polynomial A) 0)) (IsIso.inv_hom_id _)
  have : IsClosedImmersion ιZ := hZ
  exact WeilConjectures.PoincareDuality.FundSucc.locallyProjective_of_closedImmersion K (Polynomial A)
    c.p m ιZ (by rw [hZπ, Category.comp_id])

private theorem he_of {X Y : Scheme.{0}} {u : X ⟶ Y} (c : Model u) [IsFinite c.p] (y : Y) :
    topologicalKrullDim ↥((c.j ≫ c.p).base ⁻¹' {y}) ≤ 0 := by
  have hdis := (c.j ≫ c.p).isDiscrete_preimage_singleton y
  have : DiscreteTopology ↥((c.j ≫ c.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
  exact topologicalKrullDim_zero_of_discreteTopology _

theorem fac_of {A : Type} [CommRing A] {X : Scheme.{0}} {u : X ⟶ Spec (.of (Polynomial A))}
    (c : Model u) (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)))) :
    cf.j ≫ cf.p = ((c.j ≫ c.p) ≫ P1.ιU A) ≫ P1.π A := by
  rw [cf.fac, c.fac, Category.assoc, P1.ιU_π]

theorem hw_of (K : Type) [Field K] (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] :
    LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
  rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
  exact RingHom.finiteType_algebraMap.mpr inferInstance

theorem hY_of (ℓ : ℕ) {K : Type} [Field K] (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] :
    IsUnit (ℓ : Γ(Spec (.of (Polynomial A)), ⊤)) :=
  isUnit_natCast (Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A)) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ

theorem hS_of (ℓ : ℕ) {K : Type} [Field K] (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] :
    IsUnit (ℓ : Γ(Spec (.of A), ⊤)) :=
  isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ

set_option backward.isDefEq.respectTransparency.types false in
theorem chart_app (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p)
    (ν : ℕ) {ζ : A} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1)) :
    affineLineChartTrace ℓ K hℓ A u c cf hf ν hζ hu =
      (affineLineChartLerayIso ℓ K hℓ A u c cf hf).hom.app ν ≫
        (RfShriek.higher (P1.ιU A) (P1.π A) 2).map ((degZero ℓ c).app ν) ≫
          (affineLineTraceLevel ℓ K hℓ A ν hζ hu).hom := by
  rw [degZero_app]
  rfl

set_option backward.isDefEq.respectTransparency.types false in
theorem leray_eq (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [IsNoetherianRing A] [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    {X : Scheme.{0}} [TopologicalSpace.NoetherianSpace X]
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p) :
    affineLineChartLerayIso ℓ K hℓ A u c cf hf =
      lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) cf.j cf.p
          (P1.ιU A) (P1.π A) c.j c.p hf (hq_of K A) (hr_of K A c) (fac_of c cf) 1 0 ℓ (WeilConjectures.Etale.RST310.affineLine_fibre_dim_le_one A)
          (he_of c) (hY_of ℓ hℓ A) (hS_of ℓ hℓ A) := rfl

set_option backward.isDefEq.respectTransparency.types false in

theorem L0 (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] [IsNoetherianRing A] [IsNoetherianRing A']
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A')))] (φ : A →+* A')
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p)
    (u' : X' ⟶ Spec (.of (Polynomial A'))) [Flat u'] [LocallyOfFinitePresentation u']
    (c' : Model u') [IsFinite c'.p]
    (cf' : Model (u' ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A' →+* Polynomial A'))))
    (hf' : LocallyProjective K cf'.p)
    {vX : X' ⟶ X} {vPc : c'.P ⟶ c.P} {vPf : cf'.P ⟶ cf.P}
    {g' : P1 A' ⟶ P1 A} {uA : Spec (.of (Polynomial A')) ⟶ Spec (.of (Polynomial A))}
    (hJc : IsPullback vX c'.j c.j vPc) (hPc : IsPullback vPc c'.p c.p uA)
    (hJ : IsPullback uA (P1.ιU A') (P1.ιU A) g')
    (hP : IsPullback g' (P1.π A') (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hJf : IsPullback vX cf'.j cf.j vPf)
    (hPf : IsPullback vPf cf'.p cf.p (Spec.map (CommRingCat.ofHom φ)))
    (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        ((@id (CurveTr.Dsh ℓ X ⋙ RfShriek.higher cf.j cf.p (2 * (1 + 0)) ≅ CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * 0) ⋙ RfShriek.higher (P1.ιU A) (P1.π A) (2 * 1)) (affineLineChartLerayIso ℓ K hℓ A u c cf hf)).hom.app ν) ≫
      (higherShriekBaseChange (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP (2 * 1)).app
        ((RfShriek.higher c.j c.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (RfShriek.higher (P1.ιU A') (P1.π A') (2 * 1)).map
        ((higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJc hPc (2 * 0)).app ν) =
    (higherShriekBaseChangeLevels ℓ cf.j cf.p cf'.j cf'.p hJf hPf (2 * (1 + 0))).app ν ≫
      (@id (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher cf'.j cf'.p (2 * (1 + 0)) ≅ CurveTr.Dsh ℓ X' ⋙ RfShriek.higher c'.j c'.p (2 * 0) ⋙ RfShriek.higher (P1.ιU A') (P1.π A') (2 * 1)) (affineLineChartLerayIso ℓ K hℓ A' u' c' cf' hf')).hom.app ν :=
  lerayNativeLevelsNatIso_baseChange
    (Spec.map (CommRingCat.ofHom (algebraMap K A))) (Spec.map (CommRingCat.ofHom (algebraMap K A')))
    hf (hq_of K A) (hr_of K A c) (fac_of c cf) hf' (hq_of K A') (hr_of K A' c') (fac_of c' cf')
    hJf hPf hJ hP hJc hPc 1 0 ℓ (WeilConjectures.Etale.RST310.affineLine_fibre_dim_le_one A) (WeilConjectures.Etale.RST310.affineLine_fibre_dim_le_one A') (he_of c) (he_of c')
    (hY_of ℓ hℓ A) (hY_of ℓ hℓ A') (hS_of ℓ hℓ A) (hS_of ℓ hℓ A')
    _ (leray_eq ℓ K hℓ A u c cf hf) _ (leray_eq ℓ K hℓ A' u' c' cf' hf') ν

set_option maxHeartbeats 300000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem La (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] [IsNoetherianRing A] [IsNoetherianRing A']
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A')))] (φ : A →+* A')
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p)
    (u' : X' ⟶ Spec (.of (Polynomial A'))) [Flat u'] [LocallyOfFinitePresentation u']
    (c' : Model u') [IsFinite c'.p]
    (cf' : Model (u' ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A' →+* Polynomial A'))))
    (hf' : LocallyProjective K cf'.p)
    {vX : X' ⟶ X} {vPc : c'.P ⟶ c.P} {vPf : cf'.P ⟶ cf.P}
    {g' : P1 A' ⟶ P1 A} {uA : Spec (.of (Polynomial A')) ⟶ Spec (.of (Polynomial A))}
    (hJc : IsPullback vX c'.j c.j vPc) (hPc : IsPullback vPc c'.p c.p uA)
    (hJ : IsPullback uA (P1.ιU A') (P1.ιU A) g')
    (hP : IsPullback g' (P1.π A') (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hJf : IsPullback vX cf'.j cf.j vPf)
    (hPf : IsPullback vPf cf'.p cf.p (Spec.map (CommRingCat.ofHom φ)))
    (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        ((@id (CurveTr.Dsh ℓ X ⋙ RfShriek.higher cf.j cf.p 2 ≅ CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p (2 * 0) ⋙ RfShriek.higher (P1.ιU A) (P1.π A) 2) (affineLineChartLerayIso ℓ K hℓ A u c cf hf)).hom.app ν) ≫
      (higherShriekBaseChange (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP 2).app
        ((RfShriek.higher c.j c.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (RfShriek.higher (P1.ιU A') (P1.π A') 2).map
        ((higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJc hPc (2 * 0)).app ν) =
    (higherShriekBaseChangeLevels ℓ cf.j cf.p cf'.j cf'.p hJf hPf 2).app ν ≫
      (@id (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher cf'.j cf'.p 2 ≅ CurveTr.Dsh ℓ X' ⋙ RfShriek.higher c'.j c'.p (2 * 0) ⋙ RfShriek.higher (P1.ιU A') (P1.π A') 2) (affineLineChartLerayIso ℓ K hℓ A' u' c' cf' hf')).hom.app ν :=
  L0 ℓ K hℓ φ u c cf hf u' c' cf' hf' hJc hPc hJ hP hJf hPf ν

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem Lb (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] [IsNoetherianRing A] [IsNoetherianRing A']
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A')))] (φ : A →+* A')
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p)
    (u' : X' ⟶ Spec (.of (Polynomial A'))) [Flat u'] [LocallyOfFinitePresentation u']
    (c' : Model u') [IsFinite c'.p]
    (cf' : Model (u' ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A' →+* Polynomial A'))))
    (hf' : LocallyProjective K cf'.p)
    {vX : X' ⟶ X} {vPc : c'.P ⟶ c.P} {vPf : cf'.P ⟶ cf.P}
    {g' : P1 A' ⟶ P1 A} {uA : Spec (.of (Polynomial A')) ⟶ Spec (.of (Polynomial A))}
    (hJc : IsPullback vX c'.j c.j vPc) (hPc : IsPullback vPc c'.p c.p uA)
    (hJ : IsPullback uA (P1.ιU A') (P1.ιU A) g')
    (hP : IsPullback g' (P1.π A') (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hJf : IsPullback vX cf'.j cf.j vPf)
    (hPf : IsPullback vPf cf'.p cf.p (Spec.map (CommRingCat.ofHom φ)))
    (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        ((@id (CurveTr.Dsh ℓ X ⋙ RfShriek.higher cf.j cf.p 2 ≅ CurveTr.Dsh ℓ X ⋙ RfShriek.higher c.j c.p 0 ⋙ RfShriek.higher (P1.ιU A) (P1.π A) 2) (affineLineChartLerayIso ℓ K hℓ A u c cf hf)).hom.app ν) ≫
      (higherShriekBaseChange (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP 2).app
        ((RfShriek.higher c.j c.p 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (RfShriek.higher (P1.ιU A') (P1.π A') 2).map
        ((higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJc hPc 0).app ν) =
    (higherShriekBaseChangeLevels ℓ cf.j cf.p cf'.j cf'.p hJf hPf 2).app ν ≫
      (@id (CurveTr.Dsh ℓ X' ⋙ RfShriek.higher cf'.j cf'.p 2 ≅ CurveTr.Dsh ℓ X' ⋙ RfShriek.higher c'.j c'.p 0 ⋙ RfShriek.higher (P1.ιU A') (P1.π A') 2) (affineLineChartLerayIso ℓ K hℓ A' u' c' cf' hf')).hom.app ν :=
  La ℓ K hℓ φ u c cf hf u' c' cf' hf' hJc hPc hJ hP hJf hPf ν

set_option backward.isDefEq.respectTransparency.types false in
theorem leray_bc (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] [IsNoetherianRing A] [IsNoetherianRing A']
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A')))] (φ : A →+* A')
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p)
    (u' : X' ⟶ Spec (.of (Polynomial A'))) [Flat u'] [LocallyOfFinitePresentation u']
    (c' : Model u') [IsFinite c'.p]
    (cf' : Model (u' ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A' →+* Polynomial A'))))
    (hf' : LocallyProjective K cf'.p)
    {vX : X' ⟶ X} {vPc : c'.P ⟶ c.P} {vPf : cf'.P ⟶ cf.P}
    {g' : P1 A' ⟶ P1 A} {uA : Spec (.of (Polynomial A')) ⟶ Spec (.of (Polynomial A))}
    (hJc : IsPullback vX c'.j c.j vPc) (hPc : IsPullback vPc c'.p c.p uA)
    (hJ : IsPullback uA (P1.ιU A') (P1.ιU A) g')
    (hP : IsPullback g' (P1.π A') (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hJf : IsPullback vX cf'.j cf.j vPf)
    (hPf : IsPullback vPf cf'.p cf.p (Spec.map (CommRingCat.ofHom φ)))
    (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        ((affineLineChartLerayIso ℓ K hℓ A u c cf hf).hom.app ν) ≫
      (higherShriekBaseChange (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP 2).app
        ((RfShriek.higher c.j c.p 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
      (RfShriek.higher (P1.ιU A') (P1.π A') 2).map
        ((higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJc hPc 0).app ν) =
    (higherShriekBaseChangeLevels ℓ cf.j cf.p cf'.j cf'.p hJf hPf 2).app ν ≫
      (affineLineChartLerayIso ℓ K hℓ A' u' c' cf' hf').hom.app ν :=
  Lb ℓ K hℓ φ u c cf hf u' c' cf' hf' hJc hPc hJ hP hJf hPf ν

end RST310

open RST310

set_option backward.isDefEq.respectTransparency.types false in

/-- The chart trace commutes with base change -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (φ : A →+* A')
    {X X' : Scheme.{0}} [TopologicalSpace.NoetherianSpace X] [TopologicalSpace.NoetherianSpace X']
    (u : X ⟶ Spec (.of (Polynomial A))) [Flat u] [LocallyOfFinitePresentation u]
    (c : Model u) [IsFinite c.p]
    (cf : Model (u ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A →+* Polynomial A))))
    (hf : LocallyProjective K cf.p)
    (u' : X' ⟶ Spec (.of (Polynomial A'))) [Flat u'] [LocallyOfFinitePresentation u']
    (c' : Model u') [IsFinite c'.p]
    (cf' : Model (u' ≫ Spec.map (CommRingCat.ofHom (Polynomial.C : A' →+* Polynomial A'))))
    (hf' : LocallyProjective K cf'.p)
    {vX : X' ⟶ X} {vPc : c'.P ⟶ c.P} {vPf : cf'.P ⟶ cf.P}
    {g' : P1 A' ⟶ P1 A} {uA : Spec (.of (Polynomial A')) ⟶ Spec (.of (Polynomial A))}
    (hJc : IsPullback vX c'.j c.j vPc) (hPc : IsPullback vPc c'.p c.p uA)
    (hJ : IsPullback uA (P1.ιU A') (P1.ιU A) g')
    (hP : IsPullback g' (P1.π A') (P1.π A) (Spec.map (CommRingCat.ofHom φ)))
    (hJf : IsPullback vX cf'.j cf.j vPf)
    (hPf : IsPullback vPf cf'.p cf.p (Spec.map (CommRingCat.ofHom φ)))
    (ν : ℕ) {ζ : A} {ζ' : A'} (hζ : ζ ^ (ℓ ^ (ν + 1)) = 1)
    (hu : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ ^ k - 1))
    (hζ' : ζ' ^ (ℓ ^ (ν + 1)) = 1)
    (hu' : ∀ k : ℕ, 0 < k → k < ℓ ^ (ν + 1) → IsUnit (ζ' ^ k - 1))
    (hroot : φ ζ = ζ') :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        (affineLineChartTrace ℓ K hℓ A u c cf hf ν hζ hu) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ)) ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ cf.j cf.p cf'.j cf'.p hJf hPf 2).app ν ≫
        affineLineChartTrace ℓ K hℓ A' u' c' cf' hf' ν hζ' hu' := by
  haveI : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  haveI : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing K A'
  haveI := hw_of K A
  haveI := hw_of K A'
  have hNat : (smallEtalePullback (Spec.map (CommRingCat.ofHom φ))).map
        ((RfShriek.higher (P1.ιU A) (P1.π A) 2).map ((degZero ℓ c).app ν)) ≫
      (higherShriekBaseChange (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP 2).app
        ((CurveTr.Dsh ℓ (Spec (.of (Polynomial A)))).obj ν) =
        (higherShriekBaseChange (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP 2).app
            ((RfShriek.higher c.j c.p 0).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
          (RfShriek.higher (P1.ιU A') (P1.π A') 2).map
            ((smallEtalePullback uA).map ((degZero ℓ c).app ν)) :=
    higherShriekBaseChange_naturality (P1.ιU A) (P1.π A) (P1.ιU A') (P1.π A') hJ hP 2
      ((degZero ℓ c).app ν)
  have hT : (smallEtalePullback uA).map ((degZero ℓ c).app ν) ≫
      (constIso uA ((CurveTr.Lseq ℓ).obj ν)).hom =
        (higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJc hPc 0).app ν ≫
          (degZero ℓ c').app ν :=
    qfTraceConstLevels_baseChange ℓ c c' hJc hPc ν
  rw [chart_app ℓ K hℓ A u c cf hf ν hζ hu, chart_app ℓ K hℓ A' u' c' cf' hf' ν hζ' hu']
  exact chart_abstract (smallEtalePullback (Spec.map (CommRingCat.ofHom φ)))
    (RfShriek.higher (P1.ιU A') (P1.π A') 2)
    (leray_bc ℓ K hℓ φ u c cf hf u' c' cf' hf' hJc hPc hJ hP hJf hPf ν) hNat hT
    (trace_bc ℓ K hℓ φ hJ hP ν hζ hu hζ' hu' hroot)

end WeilConjectures.Etale
end

end
