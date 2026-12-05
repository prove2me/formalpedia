-- Prove2me | solution 1 for WeilConjectures.Etale.relativeChartTopLevels_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-04T01:27:46.278277+00:00
-- url     : https://prove2.me/submissions/b786577f-adcd-4331-a040-d71eca6d8fc1

import Mathlib
import Definitions.hex_8e.hex_f8.Def_WeilConjectures_Etale_RelativeChartTopLevelsHeavy
import Theorems.hex_a2.hex_e4.Thm_WeilConjectures_Etale_higherShriekBaseChangeLevels_app
import Theorems.hex_94.hex_37.Thm_WeilConjectures_Etale_higherShriekBaseChange_naturality
import Theorems.hex_b3.hex_6d.Thm_WeilConjectures_Etale_lerayNativeLevelsNatIso_baseChange
import Theorems.hex_ff.hex_2e.Thm_WeilConjectures_Etale_qfTraceConstLevels_baseChange
import Theorems.hex_c4.hex_79.Thm_WeilConjectures_Etale_relativeAffineSpaceTop_baseChange

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relativeChartTopLevels_baseChange`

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

namespace WeilConjectures.Etale.A42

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

set_option backward.isDefEq.respectTransparency.types false in

private theorem chart_eq (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (c : Model (u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hc : LocallyProjective K c.p)
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A)))]
    (hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p)
    (hdim : ∀ s : Spec (.of A), topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ d)
    (hdim₀ : ∀ y : Spec (.of (MvPolynomial (Fin d) A)),
      topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) A)), ⊤)))
    (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤))) :
    relativeChartTopLevels ℓ hℓ A d u a ha C hC c hc =
      ((lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p C.j C.p a.j a.p
          hc hC ha hfac d 0 ℓ hdim hdim₀ hY hS :
          CurveTr.Dsh ℓ X ⋙ higher c (2 * d) ≅
            CurveTr.Dsh ℓ X ⋙ higher a 0 ⋙ higher C (2 * d)).hom ≫
        (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (degZero ℓ a) (higher C (2 * d)) ≫
        (relativeAffineSpaceTop ℓ hℓ A d C hC).hom) := rfl

set_option backward.isDefEq.respectTransparency.types false in

private theorem chart_app (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) (A : Type) [CommRing A] [Algebra K A] [Algebra.FiniteType K A] (d : ℕ)
    {X : Scheme.{0}} (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (c : Model (u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hc : LocallyProjective K c.p)
    [LocallyOfFiniteType (c.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [LocallyOfFiniteType (C.p ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))]
    [IsLocallyNoetherian (Spec (.of A))] [IsLocallyNoetherian (Spec (.of (MvPolynomial (Fin d) A)))]
    (hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p)
    (hdim : ∀ s : Spec (.of A), topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ d)
    (hdim₀ : ∀ y : Spec (.of (MvPolynomial (Fin d) A)),
      topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ 0)
    (hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) A)), ⊤)))
    (hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤))) (ν : ℕ) :
    (relativeChartTopLevels ℓ hℓ A d u a ha C hC c hc).app ν =
      (lerayNativeLevelsNatIso (Spec.map (CommRingCat.ofHom (algebraMap K A))) c.j c.p C.j C.p a.j a.p
          hc hC ha hfac d 0 ℓ hdim hdim₀ hY hS).hom.app ν ≫
        (RfShriek.higher C.j C.p (2 * d)).map ((degZero ℓ a).app ν) ≫
          (relativeAffineSpaceTop ℓ hℓ A d C hC).hom.app ν := by
  rw [chart_eq ℓ hℓ A d u a ha C hC c hc hfac hdim hdim₀ hY hS]
  simp only [NatTrans.comp_app, Functor.associator_inv_app, Functor.whiskerRight_app,
    Category.id_comp]

end WeilConjectures.Etale.A42

namespace WeilConjectures.Etale

open A42

set_option maxHeartbeats 3200000 in
set_option backward.isDefEq.respectTransparency.types false in

/-- (Var 2): the relative chart trace commutes with base change of the coefficient algebra -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {K : Type} [Field K] [IsAlgClosed K]
    (hℓ : (ℓ : K) ≠ 0) {A A' : Type} [CommRing A] [Algebra K A] [Algebra.FiniteType K A]
    [CommRing A'] [Algebra K A'] [Algebra.FiniteType K A'] (φ : A →ₐ[K] A') (d : ℕ)
    {X X' : Scheme.{0}}
    (u : X ⟶ Spec (.of (MvPolynomial (Fin d) A)))
    [Flat u] [LocallyOfFinitePresentation u] [LocallyQuasiFinite u]
    [TopologicalSpace.NoetherianSpace X]
    (a : Model u) [IsFinite a.p] (ha : LocallyProjective K a.p)
    (C : Model (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hC : LocallyProjective K C.p)
    (c : Model (u ≫ Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A)))))
    (hc : LocallyProjective K c.p)
    (u' : X' ⟶ Spec (.of (MvPolynomial (Fin d) A')))
    [Flat u'] [LocallyOfFinitePresentation u'] [LocallyQuasiFinite u']
    [TopologicalSpace.NoetherianSpace X']
    (a' : Model u') [IsFinite a'.p] (ha' : LocallyProjective K a'.p)
    (C' : Model (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin d) A')))))
    (hC' : LocallyProjective K C'.p)
    (c' : Model (u' ≫ Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin d) A')))))
    (hc' : LocallyProjective K c'.p)
    {vX : X' ⟶ X} {vPa : a'.P ⟶ a.P} {vPC : C'.P ⟶ C.P} {vPc : c'.P ⟶ c.P}
    (hJa : IsPullback vX a'.j a.j vPa)
    (hPa : IsPullback vPa a'.p a.p
      (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom))))
    (hJC : IsPullback (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom)))
      C'.j C.j vPC)
    (hPC : IsPullback vPC C'.p C.p (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (hJc : IsPullback vX c'.j c.j vPc)
    (hPc : IsPullback vPc c'.p c.p (Spec.map (CommRingCat.ofHom φ.toRingHom))) (ν : ℕ) :
    (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
        ((relativeChartTopLevels ℓ hℓ A d u a ha C hC c hc).app ν) ≫
        (constIso (Spec.map (CommRingCat.ofHom φ.toRingHom)) ((CurveTr.Lseq ℓ).obj ν)).hom =
      (higherShriekBaseChangeLevels ℓ c.j c.p c'.j c'.p hJc hPc (2 * d)).app ν ≫
        (relativeChartTopLevels ℓ hℓ A' d u' a' ha' C' hC' c' hc').app ν := by
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing K A
  have : IsNoetherianRing A' := Algebra.FiniteType.isNoetherianRing K A'
  have hw : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have hw' : LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap K A'))) := by
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  have : SmoothOfRelativeDimension d (C.j ≫ C.p) := C.fac.symm ▸ relativePolynomial_smooth A d
  have : SmoothOfRelativeDimension d (C'.j ≫ C'.p) := C'.fac.symm ▸ relativePolynomial_smooth A' d
  have hfin : LocallyQuasiFinite (a.j ≫ a.p) := a.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u)
  have hfin' : LocallyQuasiFinite (a'.j ≫ a'.p) :=
    a'.fac.symm ▸ inferInstanceAs (LocallyQuasiFinite u')
  have hdim₀ (y : Spec (.of (MvPolynomial (Fin d) A))) :
      topologicalKrullDim ↥((a.j ≫ a.p).base ⁻¹' {y}) ≤ 0 := by
    have hdis := (a.j ≫ a.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((a.j ≫ a.p).base ⁻¹' {y}) := isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdim₀' (y : Spec (.of (MvPolynomial (Fin d) A'))) :
      topologicalKrullDim ↥((a'.j ≫ a'.p).base ⁻¹' {y}) ≤ 0 := by
    have hdis := (a'.j ≫ a'.p).isDiscrete_preimage_singleton y
    have : DiscreteTopology ↥((a'.j ≫ a'.p).base ⁻¹' {y}) :=
      isDiscrete_iff_discreteTopology.mp hdis
    exact topologicalKrullDim_zero_of_discreteTopology _
  have hdim (s : Spec (.of A)) : topologicalKrullDim ↥((C.j ≫ C.p).base ⁻¹' {s}) ≤ d :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (C.j ≫ C.p) d s
  have hdim' (s : Spec (.of A')) : topologicalKrullDim ↥((C'.j ≫ C'.p).base ⁻¹' {s}) ≤ d :=
    SmoothOfRelativeDimension.topologicalKrullDim_preimage_singleton_le (C'.j ≫ C'.p) d s
  have hfac : c.j ≫ c.p = ((a.j ≫ a.p) ≫ C.j) ≫ C.p := by
    rw [c.fac, a.fac, Category.assoc, C.fac]
  have hfac' : c'.j ≫ c'.p = ((a'.j ≫ a'.p) ≫ C'.j) ≫ C'.p := by
    rw [c'.fac, a'.fac, Category.assoc, C'.fac]
  have hY : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) A)), ⊤)) :=
    isUnit_natCast
      (Spec.map (CommRingCat.ofHom (algebraMap A (MvPolynomial (Fin d) A))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hY' : IsUnit (ℓ : Γ(Spec (.of (MvPolynomial (Fin d) A')), ⊤)) :=
    isUnit_natCast
      (Spec.map (CommRingCat.ofHom (algebraMap A' (MvPolynomial (Fin d) A'))) ≫
        Spec.map (CommRingCat.ofHom (algebraMap K A'))) ℓ hℓ
  have hS : IsUnit (ℓ : Γ(Spec (.of A), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A))) ℓ hℓ
  have hS' : IsUnit (ℓ : Γ(Spec (.of A'), ⊤)) :=
    isUnit_natCast (Spec.map (CommRingCat.ofHom (algebraMap K A'))) ℓ hℓ
  have hE5 := lerayNativeLevelsNatIso_baseChange
    (Spec.map (CommRingCat.ofHom (algebraMap K A))) (Spec.map (CommRingCat.ofHom (algebraMap K A')))
    hc hC ha hfac hc' hC' ha' hfac' hJc hPc hJC hPC hJa hPa d 0 ℓ
    hdim hdim' hdim₀ hdim₀' hY hY' hS hS' _ rfl _ rfl ν
  have hNat : (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom))).map
        ((RfShriek.higher C.j C.p (2 * d)).map ((degZero ℓ a).app ν)) ≫
      (higherShriekBaseChange C.j C.p C'.j C'.p hJC hPC (2 * d)).app
        ((CurveTr.Dsh ℓ (Spec (.of (MvPolynomial (Fin d) A)))).obj ν) =
        (higherShriekBaseChange C.j C.p C'.j C'.p hJC hPC (2 * d)).app
            ((RfShriek.higher a.j a.p (2 * 0)).obj ((CurveTr.Dsh ℓ X).obj ν)) ≫
          (RfShriek.higher C'.j C'.p (2 * d)).map
            ((smallEtalePullback
                (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom)))).map
              ((degZero ℓ a).app ν)) :=
    higherShriekBaseChange_naturality C.j C.p C'.j C'.p hJC hPC (2 * d) ((degZero ℓ a).app ν)
  have hT : (smallEtalePullback
        (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom)))).map
        ((degZero ℓ a).app ν) ≫
      (constIso (Spec.map (CommRingCat.ofHom (MvPolynomial.map (σ := Fin d) φ.toRingHom)))
        ((CurveTr.Lseq ℓ).obj ν)).hom =
        (higherShriekBaseChangeLevels ℓ a.j a.p a'.j a'.p hJa hPa 0).app ν ≫
          (degZero ℓ a').app ν :=
    qfTraceConstLevels_baseChange ℓ a a' hJa hPa ν
  have hB7 := relativeAffineSpaceTop_baseChange ℓ hℓ φ d C hC C' hC' hJC hPC ν
  rw [higherShriekBaseChangeLevels_app] at hB7
  rw [chart_app ℓ hℓ A d u a ha C hC c hc hfac hdim hdim₀ hY hS ν,
    chart_app ℓ hℓ A' d u' a' ha' C' hC' c' hc' hfac' hdim' hdim₀' hY' hS' ν]
  exact chart_abstract (smallEtalePullback (Spec.map (CommRingCat.ofHom φ.toRingHom)))
    (RfShriek.higher C'.j C'.p (2 * d)) hE5 hNat hT hB7

end WeilConjectures.Etale
end

end
