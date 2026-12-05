-- Prove2me | solution 1 for AlgebraicGeometry.Etale.exists_section_lift_thickening
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:48:37.451617+00:00
-- url     : https://prove2.me/submissions/a6435e8d-8bc6-44d9-9e11-b9058fcc9547

import Mathlib
import Theorems.hex_95.hex_56.Thm_Algebra_Etale_exists_lift_of_nilIdeal
import Theorems.hex_41.hex_d2.Thm_AlgebraicGeometry_Etale_hom_ext_of_surjective_precomp

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.Etale.exists_section_lift_thickening`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.Descent

private theorem thickening_affine_kernel_nil
    {T U : Scheme.{u}} [affineT : IsAffine T] [affineU : IsAffine U]
    (j : T ⟶ U) [closedJ : IsClosedImmersion j] [surjectiveJ : Surjective j] :
    Function.Surjective j.appTop ∧
      ∀ r ∈ RingHom.ker j.appTop.hom, IsNilpotent r := by
  have hsurj := (IsClosedImmersion.isAffine_surjective_of_isAffine j).2
  letI surjectiveSpec : Surjective (Spec.map j.appTop) :=
    (MorphismProperty.arrow_mk_iso_iff @Surjective (arrowIsoSpecΓOfIsAffine j)).mp
      (show Surjective j from inferInstance)
  have hcomap : Function.Surjective (PrimeSpectrum.comap j.appTop.hom) :=
    (Spec.map j.appTop).surjective
  have hnil : RingHom.ker j.appTop.hom ≤ nilradical Γ(U, ⊤) :=
    (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical
      (f := j.appTop.hom)).mp hcomap.denseRange
  exact ⟨hsurj, fun r hr ↦ mem_nilradical.mp (hnil hr)⟩

private theorem affineSectionLift_thickening
    {T U Y : Scheme.{u}} [affineT : IsAffine T] [affineU : IsAffine U]
    [affineY : IsAffine Y] (j : T ⟶ U)
    [closedJ : IsClosedImmersion j] [surjectiveJ : Surjective j]
    (g : Y ⟶ U) [etaleG : Etale g] (t : T ⟶ Y) (ht : t ≫ g = j) :
    ∃ s : U ⟶ Y, s ≫ g = 𝟙 U ∧ j ≫ s = t := by
  classical
  let R := Γ(U, ⊤)
  let B := Γ(Y, ⊤)
  let A := Γ(T, ⊤)
  letI algebraRB : Algebra R B := g.appTop.hom.toAlgebra
  letI algebraRA : Algebra R A := j.appTop.hom.toAlgebra
  have hg : (g.appTop.hom).Etale :=
    (HasRingHomProperty.iff_of_isAffine (P := @Etale) (f := g)).mp etaleG
  letI etaleRB : Algebra.Etale R B := (RingHom.etale_algebraMap).mp hg
  let phi : B →ₐ[R] A :=
    { __ := t.appTop.hom
      commutes' r := by
        change t.appTop (g.appTop r) = j.appTop r
        simpa only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] using
          congrArg (fun k : T ⟶ U ↦ k.appTop r) ht }
  let q : R →ₐ[R] A := Algebra.ofId R A
  let I : Ideal R := RingHom.ker q.toRingHom
  obtain ⟨hqSurj, hnil⟩ := thickening_affine_kernel_nil j
  have hq : Function.Surjective q := hqSurj
  have hI : ∀ r ∈ I, IsNilpotent r := hnil
  let E : (R ⧸ I) ≃ₐ[R] A := Ideal.quotientKerAlgEquivOfSurjective hq
  have hE (r : R) : E (Ideal.Quotient.mk I r) = j.appTop r :=
    Ideal.quotientKerAlgEquivOfSurjective_mk hq r
  obtain ⟨ell, hell⟩ := Algebra.Etale.exists_lift_of_nilIdeal R B R I hI
    (E.symm.toAlgHom.comp phi)
  have hellBase : g.appTop ≫ CommRingCat.ofHom ell.toRingHom = 𝟙 R := by
    ext r
    exact ell.commutes r
  have hellReduction : CommRingCat.ofHom ell.toRingHom ≫ j.appTop = t.appTop := by
    ext b
    change j.appTop (ell b) = phi b
    have he := congrArg E (AlgHom.congr_fun hell b)
    simp only [AlgHom.comp_apply, Ideal.Quotient.mkₐ_eq_mk, hE] at he
    rw [he]
    exact E.apply_symm_apply (phi b)
  let s : U ⟶ Y :=
    U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ell.toRingHom) ≫ Y.isoSpec.inv
  refine ⟨s, ?_, ?_⟩
  · calc
      s ≫ g = U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ell.toRingHom) ≫
          (Y.isoSpec.inv ≫ g) := by simp only [s, Category.assoc]
      _ = U.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom ell.toRingHom) ≫
          Spec.map g.appTop ≫ U.isoSpec.inv := by
        rw [← Scheme.isoSpec_inv_naturality g]
      _ = U.isoSpec.hom ≫
          (Spec.map (CommRingCat.ofHom ell.toRingHom) ≫ Spec.map g.appTop) ≫
          U.isoSpec.inv := by simp only [Category.assoc]
      _ = U.isoSpec.hom ≫ Spec.map
          (g.appTop ≫ CommRingCat.ofHom ell.toRingHom) ≫ U.isoSpec.inv := by
        rw [← Spec.map_comp]
      _ = 𝟙 U := by
        rw [hellBase, Spec.map_id]
        simp only [Category.id_comp, Iso.hom_inv_id]
  · calc
      j ≫ s = (j ≫ U.isoSpec.hom) ≫
          Spec.map (CommRingCat.ofHom ell.toRingHom) ≫ Y.isoSpec.inv := by
        simp only [s, Category.assoc]
      _ = T.isoSpec.hom ≫ Spec.map j.appTop ≫
          Spec.map (CommRingCat.ofHom ell.toRingHom) ≫ Y.isoSpec.inv := by
        rw [← Scheme.isoSpec_hom_naturality j]
        simp only [Category.assoc]
      _ = T.isoSpec.hom ≫
          (Spec.map j.appTop ≫ Spec.map (CommRingCat.ofHom ell.toRingHom)) ≫
          Y.isoSpec.inv := by simp only [Category.assoc]
      _ = T.isoSpec.hom ≫ Spec.map
          (CommRingCat.ofHom ell.toRingHom ≫ j.appTop) ≫ Y.isoSpec.inv := by
        rw [← Spec.map_comp]
      _ = (T.isoSpec.hom ≫ Spec.map t.appTop) ≫ Y.isoSpec.inv := by
        rw [hellReduction]
        simp only [Category.assoc]
      _ = t := by
        rw [Scheme.isoSpec_hom_naturality t, Category.assoc,
          Iso.hom_inv_id, Category.comp_id]

private theorem adaptedAffineNeighbourhood_thickening
    {S0 S X : Scheme.{u}} (i : S0 ⟶ S)
    [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
    (f : X ⟶ S) (s0 : S0 ⟶ X) (hs0 : s0 ≫ f = i) (x : S) :
    ∃ (U V : S.Opens) (W : X.Opens),
      IsAffineOpen U ∧ IsAffineOpen V ∧ IsAffineOpen W ∧ x ∈ U ∧
      U ≤ V ∧ W ≤ f ⁻¹ᵁ V ∧ i ⁻¹ᵁ U ≤ s0 ⁻¹ᵁ W := by
  obtain ⟨t, ht⟩ := i.surjective x
  obtain ⟨V, hV, hxV, hVtop⟩ :=
    exists_isAffineOpen_mem_and_subset (X := S) (U := ⊤) (x := x) (by trivial)
  have hst : f (s0 t) = x := by
    calc
      f (s0 t) = (s0 ≫ f) t := (Scheme.Hom.comp_apply s0 f t).symm
      _ = i t := congrArg (fun k : S0 ⟶ S ↦ k t) hs0
      _ = x := ht
  have hsV : s0 t ∈ f ⁻¹ᵁ V := by
    change f (s0 t) ∈ V
    rw [hst]
    exact hxV
  obtain ⟨W, hW, htW, hWV⟩ := exists_isAffineOpen_mem_and_subset hsV
  have hiHomeomorph : IsHomeomorph i :=
    isHomeomorph_iff_isEmbedding_surjective.mpr
      ⟨i.isClosedEmbedding.isEmbedding, i.surjective⟩
  let O : S.Opens :=
    ⟨i '' (s0 ⁻¹ᵁ W : Set S0),
      hiHomeomorph.isOpenMap _ (s0 ⁻¹ᵁ W).isOpen⟩
  have hxO : x ∈ O := ⟨t, htW, ht⟩
  obtain ⟨U, hU, hxU, hUVO⟩ :=
    exists_isAffineOpen_mem_and_subset (show x ∈ V ⊓ O from ⟨hxV, hxO⟩)
  refine ⟨U, V, W, hU, hV, hW, hxU, ?_, hWV, ?_⟩
  · exact fun y hy ↦ (hUVO hy).1
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := (hUVO hy).2
    exact (i.isClosedEmbedding.injective hzy) ▸ hz

set_option backward.isDefEq.respectTransparency false in

private theorem sectionLiftOnAdaptedAffine
    {S0 S X : Scheme.{u}} (i : S0 ⟶ S)
    [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
    (f : X ⟶ S) [etaleF : Etale f] (s0 : S0 ⟶ X) (hs0 : s0 ≫ f = i)
    (U V : S.Opens) (W : X.Opens)
    (hU : IsAffineOpen U) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hUV : U ≤ V) (hWV : W ≤ f ⁻¹ᵁ V)
    (hInside : i ⁻¹ᵁ U ≤ s0 ⁻¹ᵁ W) :
    ∃ s : U.toScheme ⟶ X, s ≫ f = U.ι ∧
      pullback.fst i U.ι ≫ s0 = pullback.snd i U.ι ≫ s := by
  letI affineU : IsAffine U.toScheme := hU
  letI affineV : IsAffine V.toScheme := hV
  letI affineW : IsAffine W.toScheme := hW
  let w : W.toScheme ⟶ V.toScheme := f.resLE V W hWV
  let u : U.toScheme ⟶ V.toScheme := S.homOfLE hUV
  letI etaleW : Etale w :=
    IsZariskiLocalAtSource.resLE (P := @Etale) hWV etaleF
  let Y := pullback w u
  let g : Y ⟶ U.toScheme := pullback.snd w u
  letI affineY : IsAffine Y := inferInstance
  letI etaleG : Etale g := inferInstance
  let T := pullback i U.ι
  let j : T ⟶ U.toScheme := pullback.snd i U.ι
  let a : T ⟶ S0 := pullback.fst i U.ι
  letI closedJ : IsClosedImmersion j := inferInstance
  letI surjectiveJ : Surjective j := inferInstance
  letI affineT : IsAffine T := isAffine_of_isAffineHom j
  have hbase : a ≫ i = j ≫ U.ι := pullback.condition (f := i) (g := U.ι)
  have hrange : Set.range (a ≫ s0) ⊆ Set.range W.ι := by
    rintro z ⟨y, rfl⟩
    have hpoint : i (a y) = U.ι (j y) := by
      simpa only [Scheme.Hom.comp_apply] using
        congrArg (fun k : T ⟶ S ↦ k y) hbase
    have hmem : a y ∈ i ⁻¹ᵁ U := by
      change i (a y) ∈ U
      rw [hpoint]
      exact (j y).property
    exact ⟨⟨s0 (a y), hInside hmem⟩, rfl⟩
  let w0 : T ⟶ W.toScheme := IsOpenImmersion.lift W.ι (a ≫ s0) hrange
  have hw0 : w0 ≫ W.ι = a ≫ s0 := IsOpenImmersion.lift_fac _ _ _
  have hwv : w0 ≫ w = j ≫ u := by
    apply (cancel_mono V.ι).mp
    calc
      (w0 ≫ w) ≫ V.ι = w0 ≫ (W.ι ≫ f) := by
        rw [Category.assoc, Scheme.Hom.resLE_comp_ι]
      _ = a ≫ (s0 ≫ f) := by rw [← Category.assoc, hw0, Category.assoc]
      _ = a ≫ i := by rw [hs0]
      _ = j ≫ U.ι := hbase
      _ = (j ≫ u) ≫ V.ι := by
        simp only [u, Category.assoc, Scheme.homOfLE_ι]
  let t0 : T ⟶ Y := pullback.lift w0 j hwv
  have ht0 : t0 ≫ g = j := pullback.lift_snd _ _ _
  obtain ⟨sY, hsY, hreduce⟩ := affineSectionLift_thickening j g t0 ht0
  let p : Y ⟶ X := pullback.fst w u ≫ W.ι
  have hp : p ≫ f = g ≫ U.ι := by
    calc
      p ≫ f = pullback.fst w u ≫ (w ≫ V.ι) := by
        rw [show p = pullback.fst w u ≫ W.ι from rfl, Category.assoc, Scheme.Hom.resLE_comp_ι]
      _ = (pullback.fst w u ≫ w) ≫ V.ι := (Category.assoc _ _ _).symm
      _ = (pullback.snd w u ≫ u) ≫ V.ι := by rw [pullback.condition]
      _ = g ≫ U.ι := by simp only [g, u, Category.assoc, Scheme.homOfLE_ι]
  refine ⟨sY ≫ p, ?_, ?_⟩
  · rw [Category.assoc, hp, ← Category.assoc, hsY, Category.id_comp]
  · calc
      a ≫ s0 = w0 ≫ W.ι := hw0.symm
      _ = t0 ≫ p := by
        simp only [t0, p, pullback.lift_fst_assoc]
      _ = (j ≫ sY) ≫ p := by rw [hreduce]
      _ = j ≫ (sY ≫ p) := Category.assoc _ _ _

private theorem localSectionLifts_thickening
    {S0 S X : Scheme.{u}} (i : S0 ⟶ S) [closedI : IsClosedImmersion i] [surjectiveI : Surjective i]
    (f : X ⟶ S) [etaleF : Etale f] (s0 : S0 ⟶ X) (hs0 : s0 ≫ f = i) :
    ∃ (U : Scheme.OpenCover.{u} S) (s : ∀ k, U.X k ⟶ X),
      (∀ k, IsAffine (U.X k)) ∧ (∀ k, s k ≫ f = U.f k) ∧
      ∀ k, pullback.fst i (U.f k) ≫ s0 = pullback.snd i (U.f k) ≫ s k := by
  classical
  choose U V W hU hV hW hx hUV hWV hInside using
    (fun x : S ↦ adaptedAffineNeighbourhood_thickening i f s0 hs0 x)
  have hcover : TopologicalSpace.IsOpenCover U := by
    apply top_unique
    intro x hxTop
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  let C : Scheme.OpenCover.{u} S := S.openCoverOfIsOpenCover U hcover
  have hLocal (x : S) :
      ∃ s : (U x).toScheme ⟶ X, s ≫ f = (U x).ι ∧
        pullback.fst i (U x).ι ≫ s0 = pullback.snd i (U x).ι ≫ s :=
    sectionLiftOnAdaptedAffine i f s0 hs0 (U x) (V x) (W x)
      (hU x) (hV x) (hW x) (hUV x) (hWV x) (hInside x)
  choose s hs hred using hLocal
  refine ⟨C, s, ?_, hs, hred⟩
  intro x
  exact hU x

end WeilConjectures.Descent

/-- Sections of an étale morphism extend from a thickening -/
theorem _root_.solution
    {S0 S X : Scheme.{u}} (i : S0 ⟶ S) [IsClosedImmersion i] [Surjective i]
    (f : X ⟶ S) [Etale f] (s0 : S0 ⟶ X) (hs0 : s0 ≫ f = i) :
    ∃ s : S ⟶ X, s ≫ f = 𝟙 S ∧ i ≫ s = s0 := by
  obtain ⟨U, s, hAffine, hSections, hLocal⟩ :=
    WeilConjectures.Descent.localSectionLifts_thickening i f s0 hs0
  have hRestriction (k : U.I₀) {T : Scheme.{u}} (a : T ⟶ S0) (b : T ⟶ U.X k)
      (hComm : a ≫ i = b ≫ U.f k) : a ≫ s0 = b ≫ s k := by
    have h := congrArg (fun v => pullback.lift a b hComm ≫ v) (hLocal k)
    simpa only [Category.assoc, pullback.lift_fst_assoc, pullback.lift_snd_assoc] using h
  have hCompatible (k l : U.I₀) :
      pullback.fst (U.f k) (U.f l) ≫ s k = pullback.snd (U.f k) (U.f l) ≫ s l := by
    let W := pullback (U.f k) (U.f l)
    let w : W ⟶ S := pullback.fst (U.f k) (U.f l) ≫ U.f k
    let j : pullback i w ⟶ W := pullback.snd i w
    letI surjectiveBaseChange : Surjective j := inferInstance
    apply AlgebraicGeometry.Etale.hom_ext_of_surjective_precomp j f w
      (pullback.fst (U.f k) (U.f l) ≫ s k)
      (pullback.snd (U.f k) (U.f l) ≫ s l)
    · rw [Category.assoc, hSections k]
    · rw [Category.assoc, hSections l]
      exact (pullback.condition (f := U.f k) (g := U.f l)).symm
    · have hk := hRestriction k (pullback.fst i w)
        (j ≫ pullback.fst (U.f k) (U.f l)) (by
          simpa only [Category.assoc] using pullback.condition (f := i) (g := w))
      have hl := hRestriction l (pullback.fst i w)
        (j ≫ pullback.snd (U.f k) (U.f l)) (by
          calc
            pullback.fst i w ≫ i = j ≫ w := pullback.condition (f := i) (g := w)
            _ = j ≫ (pullback.snd (U.f k) (U.f l) ≫ U.f l) :=
              congrArg (fun v => j ≫ v) (pullback.condition (f := U.f k) (g := U.f l))
            _ = (j ≫ pullback.snd (U.f k) (U.f l)) ≫ U.f l :=
              (Category.assoc _ _ _).symm)
      simpa only [Category.assoc] using hk.symm.trans hl
  let g : S ⟶ X := U.glueMorphisms s hCompatible
  refine ⟨g, ?_, ?_⟩
  · apply U.hom_ext
    intro k
    calc
      U.f k ≫ (g ≫ f) = (U.f k ≫ g) ≫ f := (Category.assoc _ _ _).symm
      _ = s k ≫ f := congrArg (fun v => v ≫ f) (U.ι_glueMorphisms s hCompatible k)
      _ = U.f k := hSections k
      _ = U.f k ≫ 𝟙 S := (Category.comp_id _).symm
  · apply (U.pullback₁ i).hom_ext
    intro k
    change pullback.fst i (U.f k) ≫ (i ≫ g) = pullback.fst i (U.f k) ≫ s0
    calc
      pullback.fst i (U.f k) ≫ (i ≫ g) = (pullback.fst i (U.f k) ≫ i) ≫ g :=
        (Category.assoc _ _ _).symm
      _ = (pullback.snd i (U.f k) ≫ U.f k) ≫ g :=
        congrArg (fun v => v ≫ g) (pullback.condition (f := i) (g := U.f k))
      _ = pullback.snd i (U.f k) ≫ (U.f k ≫ g) := Category.assoc _ _ _
      _ = pullback.snd i (U.f k) ≫ s k :=
        congrArg (fun v => pullback.snd i (U.f k) ≫ v) (U.ι_glueMorphisms s hCompatible k)
      _ = pullback.fst i (U.f k) ≫ s0 := (hLocal k).symm
end

end
