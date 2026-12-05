-- Prove2me | solution 1 for WeilConjectures.Etale.relStep_finite_degree2_image_at_stage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:54:05.837628+00:00
-- url     : https://prove2.me/submissions/d47fa589-652c-4115-ac04-e434a82fc656

import Mathlib
import Definitions.hex_5a.hex_e8.Def_WeilConjectures_Etale_ElemFibBaseChangePi
import Theorems.hex_49.hex_4e.Thm_WeilConjectures_Etale_algPt_comp_spec_preimage_algebraic
import Theorems.hex_07.hex_23.Thm_WeilConjectures_Etale_hs_of_comp_stage
import Theorems.hex_e0.hex_68.Thm_WeilConjectures_Etale_oSh_residueField_algebraic
import Theorems.hex_8e.hex_a0.Thm_WeilConjectures_Etale_relStep_stalk_finite_image2_finiteType
import Theorems.hex_8e.hex_e7.Thm_WeilConjectures_Etale_rsl_stage_facts

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.relStep_finite_degree2_image_at_stage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.defeqAttrib.useBackward true
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale

private theorem affineStage_isEtale {B : Type} [CommRing B] {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (s : Spec (.of Ω) ⟶ Spec (.of B)) (i : I₀ s) : (RSL.phi s i).Etale := by
  have hV : Etale ((J₀ s).obj i).1.hom := ((J₀ s).obj i).1.prop
  have hA : IsAffine ((𝟭 Scheme).obj ((J₀ s).obj i).1.left) := ((WeilConjectures.Etale.ShStalk.incl s).obj i).2
  have hB : IsAffine ((Functor.fromPUnit (Spec (CommRingCat.of B))).obj ((J₀ s).obj i).1.right) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  have h := HasRingHomProperty.appTop (P := @Etale) ((J₀ s).obj i).1.hom hV
  rw [RSL.phi, CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv)) h

/-- Bound on the degree-two stalk image at a stage -/
theorem _root_.solution
    (ℓ : ℕ) [Fact ℓ.Prime] (K : Type) [Field K] [PerfectField K]
    {B : Type} [CommRing B] [Algebra K B] [Algebra.FiniteType K B] (hℓ : IsUnit (ℓ : B))
    (D : ElemFibData B) {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    [SmoothOfRelativeDimension 1 (e ≫ D.f)] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [Etale j₀] [IsAffine W₀] {Ω₀ : Type} [Field Ω₀] [IsSepClosed Ω₀]
    (s : Spec (.of Ω₀) ⟶ Spec (.of B)) (l : I₀ s) (x : Spec (OSh s))
    {V : Scheme.{0}} [IsAffine V] (vJ : V ⟶ bcW₀ D e j₀ (RSL.phi s l)) [Etale vJ]
    (ν : ℕ) :
    let φ := algebraMap B (OSh s)
    let φl := RSL.phi s l
    let σl := Spec.map (CommRingCat.ofHom φl)
    let t := algPt (Spec (OSh s)) x
    let TL := t ≫ Spec.map (RSL.psi s l)
    let pL := pullback.snd D.f σl
    let v := pullback.fst pL TL
    let as := pullback.snd (bcE D e φl) v
    let JL := bcJ₀ D e j₀ φl
    let Js := pullback.snd JL (pullback.fst (bcE D e φl) v)
    let π := pullback.fst JL (pullback.fst (bcE D e φl) v)
    let hs' := pullback.snd vJ π
    (∀ z : Hfin ℓ (pullback JL (pullback.fst (bcE D e φl) v)) ν 0,
      ∃ c : Hfin ℓ _ ν 0,
      pullbackFin ℓ hs' ν 0 z = pullbackFin ℓ (hs' ≫ Js ≫ as ≫ pullback.snd pL TL) ν 0 c) →
      let m := (Scheme.pointSmallEtale TL).sheafFiber.map
        ((bcHigher D e φl 2).map (shriekGenMap ℓ JL vJ ν))
      Finite (Set.range m) ∧ Nat.card (Set.range m) ≤ ℓ ^ (ν + 1) := by
  intro φ φl σl t TL pL v as JL Js π hs' hE m
  let Bl := (RSL.Rf s).obj (op l)
  let : Algebra B Bl := φl.toAlgebra
  have : Algebra.Etale B Bl := affineStage_isEtale s l
  let : Algebra K Bl := (φl.comp (algebraMap K B)).toAlgebra
  have : IsScalarTower K B Bl := IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
  have : Algebra.FiniteType K Bl := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  have hℓL : IsUnit (ℓ : Bl) := by simpa only [map_natCast] using hℓ.map φl
  have hp0 : IsAffineHom (pullback.fst D.f σl) :=
    MorphismProperty.pullback_fst _ _ inferInstance
  have hp1 : IsAffineHom (pullback.fst e (pullback.fst D.f σl)) :=
    MorphismProperty.pullback_fst _ _ hp0
  have : IsAffine (bcW D e φl) := isAffine_of_isAffineHom (pullback.fst e (pullback.fst D.f σl))
  have : IsAffine (bcW₀ D e j₀ φl) := inferInstance
  let Dl := elemFibBaseChange D φl
  let eL := bcE D e φl
  have hPB : IsPullback (pullback.fst e (pullback.fst D.f σl)) (eL ≫ pL) (e ≫ D.f) σl :=
    (IsPullback.of_hasPullback e _).paste_vert (IsPullback.of_hasPullback D.f σl)
  have : SmoothOfRelativeDimension 1 (eL ≫ Dl.f) := by
    have := smoothOfRelativeDimension_isStableUnderBaseChange (n := 1)
    exact MorphismProperty.of_isPullback (P := @SmoothOfRelativeDimension 1) hPB inferInstance
  have hφs : (RSL.psi s l).hom.comp φl = φ := (rsl_stage_facts s).2.1 l
  have hsO := algPt_comp_spec_preimage_algebraic ((RSL.psi s l).hom.comp φl) x (by
    rw [hφs]
    exact oSh_residueField_algebraic s x)
  have ht := hs_of_comp_stage φl (RSL.psi s l).hom t hsO
  exact relStep_stalk_finite_image2_finiteType ℓ K hℓL Dl eL JL vJ TL ht ν hE

end WeilConjectures.Etale
end

end
