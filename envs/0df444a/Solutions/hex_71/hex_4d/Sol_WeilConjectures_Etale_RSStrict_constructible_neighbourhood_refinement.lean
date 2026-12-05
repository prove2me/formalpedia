-- Prove2me | solution 1 for WeilConjectures.Etale.RSStrict.constructible_neighbourhood_refinement
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:58:26.791708+00:00
-- url     : https://prove2.me/submissions/3a8213b8-e11e-4e69-b515-73a046943963

import Mathlib
import Definitions.hex_36.hex_e0.Def_WeilConjectures_Etale_RSStrict_ConstructibleNeighbourhoodRefinementDefs
import Theorems.hex_e7.hex_99.Thm_FiniteFields_Etale_isConstructibleTorsion_pullback
import Theorems.hex_6f.hex_c3.Thm_WeilConjectures_PoincareDuality_shriekGen_torsion
import Theorems.hex_33.hex_c5.Thm_WeilConjectures_Etale_RSStrict_exists_rational_lift_etale
import Theorems.hex_27.hex_6b.Thm_WeilConjectures_Etale_exists_affine_stage_refinement_bcW0
import Theorems.hex_20.hex_d8.Thm_WeilConjectures_Etale_higher_shriekGenMap_baseChange
import Theorems.hex_2e.hex_30.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_stage
import Theorems.hex_52.hex_1a.Thm_WeilConjectures_Etale_RSL_bcHigher_map_eq_zero_of_two_lt
import Theorems.hex_59.hex_a9.Thm_WeilConjectures_Etale_RSL_isConstructibleTorsion_bcHigher_shriekGen

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.RSStrict.constructible_neighbourhood_refinement`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry FiniteFields.Etale Opposite
open WeilConjectures.Etale WeilConjectures.Etale.ShStalk
open WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc
open WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale.RSStrict

private theorem etale_affineStage {B K : Type} [CommRing B] [Field K] [IsSepClosed K]
    (s : Spec (.of K) ⟶ Spec (.of B)) (i : I₀ s) : (RSL.phi s i).Etale := by
  have hV : Etale ((J₀ s).obj i).1.hom := ((J₀ s).obj i).1.prop
  have : IsAffine ((𝟭 Scheme).obj ((J₀ s).obj i).1.left) := ((WeilConjectures.Etale.ShStalk.incl s).obj i).2
  have : IsAffine ((Functor.fromPUnit (Spec (CommRingCat.of B))).obj ((J₀ s).obj i).1.right) :=
    inferInstanceAs (IsAffine (Spec (CommRingCat.of B)))
  have h := HasRingHomProperty.appTop (P := @Etale) ((J₀ s).obj i).1.hom hV
  rw [RSL.phi, CommRingCat.hom_comp]
  exact RingHom.Etale.stableUnderComposition _ _
    (RingHom.Etale.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of B)).inv)) h

set_option maxHeartbeats 800000 in

/-- Refinement of an étale neighbourhood with constructible direct images -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime]
    {K : Type} [Field K] [IsAlgClosed K] (hℓ : (ℓ : K) ≠ 0) {B : Type} [CommRing B]
    [Algebra K B] [Algebra.FiniteType K B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] [IsAffine W]
    {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W) [Etale j₀] [IsAffine W₀]
    (s : Spec (.of K) ⟶ Spec (.of B)) (ν : ℕ)
    (a : Spec (.of K) ⟶ bcW₀ D e j₀ (algebraMap B (OSh s))) (N : Nbhd a) :
    let φ := algebraMap B (OSh s)
    ∃ N' : ANbhd a, Nonempty (N'.1 ⟶ N) ∧
      ∀ q : ℕ, IsConstructibleTorsion ((bcHigher D e φ q).obj
        (shriekGen ℓ (N'.1.1.hom ≫ bcJ₀ D e j₀ φ) ν)) ∧
      IsConstructibleTorsion ((bcHigher D e φ q).obj
        (shriekGen ℓ (bcJ₀ D e j₀ φ) ν)) ∧
      (2 < q → (bcHigher D e φ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ) N'.1.1.hom ν) = 0) := by
  intro φ
  let j := N.1.hom
  let b : Spec (.of K) ⟶ N.1.left := N.2.left
  have hb : b ≫ j = a := Over.w N.2
  have : Etale j := N.1.prop
  obtain ⟨l, iP, iW, iX, hP, hJ, hA, _, V, hV, g, hg, r, hr, ⟨z, hz⟩⟩ :=
    WeilConjectures.Etale.exists_affine_stage_refinement_bcW0 D e j₀ s j (b default)
  let φl := RSL.phi s l
  let v := Spec.map (RSL.psi s l)
  let σO := Spec.map (CommRingCat.ofHom φ)
  let σl := Spec.map (CommRingCat.ofHom φl)
  let pO := pullback.snd D.f σO
  let pL := pullback.snd D.f σl
  let J := bcJ₀ D e j₀ φ
  let JL := bcJ₀ D e j₀ φl
  let j' := pullback.snd g iX
  have hj' : Etale j' := inferInstanceAs (Etale (pullback.snd g iX))
  have he : Etale (r ≫ j) := by
    rw [hr]
    exact hj'
  have hrEt : Etale r := Etale.of_comp (f := r) j
  have h0 : IsAffineHom (pullback.fst D.f σO) := MorphismProperty.pullback_fst _ _ inferInstance
  have h1 : IsAffineHom (pullback.fst e (pullback.fst D.f σO)) :=
    MorphismProperty.pullback_fst _ _ h0
  have : IsAffine (bcW D e φ) := isAffine_of_isAffineHom (pullback.fst e (pullback.fst D.f σO))
  have : IsAffine (bcW₀ D e j₀ φ) := inferInstance
  have hXl : IsAffine (bcW₀ D e j₀ φl) := by
    have h0' : IsAffineHom (pullback.fst D.f σl) := MorphismProperty.pullback_fst _ _ inferInstance
    have h1' : IsAffineHom (pullback.fst e (pullback.fst D.f σl)) :=
      MorphismProperty.pullback_fst _ _ h0'
    have : IsAffine (bcW D e φl) := isAffine_of_isAffineHom (pullback.fst e (pullback.fst D.f σl))
    infer_instance
  have : IsAffineHom iX := inferInstance
  have : IsAffine (pullback g iX) := inferInstance
  obtain ⟨b', hb', _⟩ := exists_rational_lift_etale b r z hz
  have hb'' : b' ≫ j' = a := by
    change b' ≫ pullback.snd g iX = a
    rw [← hr, ← Category.assoc, hb', hb]
  let N' := affineNbhdOf a j' b' hb''
  have hgN : Nonempty (N'.1 ⟶ N) := by
    refine ⟨⟨MorphismProperty.Over.homMk r hr, ?_⟩⟩
    apply Over.OverMorphism.ext
    exact hb'
  refine ⟨N', hgN, ?_⟩
  intro q
  have := isIso_higherShriekBaseChange_stage D e s l q (bcE D e φ) pO hJ hP
  obtain ⟨α, β, hmap⟩ := higher_shriekGenMap_baseChange ℓ (bcE D e φl) pL (bcE D e φ) pO
    hJ hP q JL J g j' hA (IsPullback.of_hasPullback g iX) ν
  let Bl := (RSL.Rf s).obj (op l)
  let : Algebra B Bl := φl.toAlgebra
  have : Algebra.Etale B Bl := etale_affineStage s l
  let : Algebra K Bl := (φl.comp (algebraMap K B)).toAlgebra
  have : IsScalarTower K B Bl := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  have : Algebra.FiniteType K Bl := Algebra.FiniteType.trans (S := B) inferInstance inferInstance
  refine ⟨(isConstructibleTorsion_iso α).mpr (isConstructibleTorsion_pullback v
    (WeilConjectures.Etale.RSL.isConstructibleTorsion_bcHigher_shriekGen ℓ hℓ D e φl (g ≫ JL) ν q)),
    (isConstructibleTorsion_iso β).mp (isConstructibleTorsion_pullback v
    (WeilConjectures.Etale.RSL.isConstructibleTorsion_bcHigher_shriekGen ℓ hℓ D e φl JL ν q)), ?_⟩
  intro hq
  have hz := WeilConjectures.Etale.RSL.bcHigher_map_eq_zero_of_two_lt ℓ hℓ D e φl
    (shriekGenMap ℓ JL g ν) ⟨ν + 1, shriekGen_torsion ℓ JL ν⟩ q hq
  exact hmap.trans (by rw [hz, CategoryTheory.Functor.map_zero, zero_comp, comp_zero])

end WeilConjectures.Etale.RSStrict
end

end
