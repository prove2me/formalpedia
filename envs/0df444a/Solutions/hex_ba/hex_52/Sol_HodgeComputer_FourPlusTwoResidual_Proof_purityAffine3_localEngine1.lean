-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.purityAffine3_localEngine1
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T18:33:34.984015+00:00
-- url     : https://prove2.me/submissions/c94b732d-8a49-4ed3-8a15-199633e0c78f

import Definitions.hex_6c.hex_e8.Def_HodgeComputerFPT_PurityAffine3_Core

set_option autoImplicit false

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite TopologicalSpace Limits
open scoped BigOperators Polynomial

namespace FptCech

open HodgeComputer.CechDeRham

universe u

section LocalEngine1Proof

variable {K : Type u} [CommRing K]

lemma SupportVanishesLocally.mono {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {N₁ N₂ : ℤ}
    (hN : N₁ ≤ N₂) (h : SupportVanishesLocally sX W N₂) :
    SupportVanishesLocally sX W N₁ :=
  fun O hOaff hO hWO n hn => h O hOaff hO hWO n (lt_of_lt_of_le hn hN)

lemma SupportVanishesLocally.congr {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W₁ W₂ : X.Opens} {N : ℤ}
    (hW : W₁ = W₂) (h : SupportVanishesLocally sX W₁ N) :
    SupportVanishesLocally sX W₂ N :=
  hW ▸ h

/-- Global supported cohomology vanishing from `SupportVanishesLocally`. -/
theorem SupportVanishesLocally.global {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {N : ℤ}
    (h : SupportVanishesLocally sX W N)
    (hX : Nonempty (FinAffineCover X)) (hW : Nonempty (FinAffineCover W.toScheme))
    (n : ℤ) (hn : n < N) :
    Subsingleton (H_dR_support (j := W.ι) (sX := sX) rfl hX hW n) := by
  let Cov := Classical.choice hX
  refine H_dR_support_vanish_of_affine_cover sX Cov.open_ Cov.isAffine
    (by rw [Cov.covers, sup_top_eq]) hX hW N ?_ n hn
  intro O hOaff _ hO hWO d hd
  exact h O hOaff hO hWO d hd

/-- Empty support (`W = ⊤`): supported cohomology vanishes in all degrees. -/
lemma SupportVanishesLocally.top {X : Scheme.{u}} [X.IsSeparated]
    (sX : X ⟶ Spec (CommRingCat.of K)) (N : ℤ) :
    SupportVanishesLocally sX ⊤ N := by
  intro O _ hO hWO n _
  have heq : (⊤ : X.Opens) ⊓ O = O := top_inf_eq O
  let e : ((⊤ : X.Opens) ⊓ O).toScheme ≅ O.toScheme := X.isoOfEq heq
  have hj : X.homOfLE (inf_le_right : (⊤ : X.Opens) ⊓ O ≤ O) = e.hom := by
    rw [← cancel_mono O.ι, Scheme.homOfLE_ι]
    simp [e]
  have : IsIso (X.homOfLE (inf_le_right : (⊤ : X.Opens) ⊓ O ≤ O)) := by
    rw [hj]; infer_instance
  exact H_dR_support_vanish_of_isIso (j := X.homOfLE (inf_le_right : (⊤ : X.Opens) ⊓ O ≤ O))
    (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hWO n

/-- Helper: pullback of a `FinAffineCover` along a scheme isomorphism. -/
private def pullbackCoverOfIso {X Y : Scheme.{u}} (Cov : FinAffineCover Y) (e : X ≅ Y) :
    FinAffineCover X where
  m := Cov.m
  open_ i := e.hom ⁻¹ᵁ Cov.open_ i
  isAffine i := by
    rw [← e.hom.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Hom.opensRange_of_isIso, top_inf_eq]
    exact Cov.isAffine i
  covers := by
    refine le_antisymm le_top ?_
    intro x _
    have hx : e.hom x ∈ ⨆ i : Fin Cov.m, Cov.open_ i := by rw [Cov.covers]; trivial
    rw [Opens.mem_iSup] at hx ⊢
    exact hx

/-- Helper: canonical isomorphism `(V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme` for `W ≤ V`. -/
private def openPreimageIso {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (V.ι ⁻¹ᵁ W).toScheme ≅ W.toScheme :=
  IsOpenImmersion.isoOfRangeEq ((V.ι ⁻¹ᵁ W).ι ≫ V.ι) W.ι (by
    have hr : ((V.ι ⁻¹ᵁ W).ι ≫ V.ι).opensRange = W.ι.opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr hWV]
    exact (Scheme.Hom.coe_opensRange _).symm.trans
      ((congrArg (fun S : X.Opens => (S : Set X)) hr).trans (Scheme.Hom.coe_opensRange _)))

@[reassoc]
private lemma openPreimageIso_hom_fac {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (openPreimageIso hWV).hom ≫ W.ι = (V.ι ⁻¹ᵁ W).ι ≫ V.ι :=
  IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _

private lemma openPreimageIso_hom_homOfLE {X : Scheme.{u}} {W V : X.Opens} (hWV : W ≤ V) :
    (openPreimageIso hWV).hom ≫ X.homOfLE hWV = (V.ι ⁻¹ᵁ W).ι := by
  rw [← cancel_mono V.ι, Category.assoc, Scheme.homOfLE_ι, openPreimageIso_hom_fac]

/-- Transport `SupportVanishesLocally` along a `K`-scheme isomorphism. -/
theorem SupportVanishesLocally.of_iso {X₁ X₂ : Scheme.{u}} [X₁.IsSeparated] [X₂.IsSeparated]
    {sX₁ : X₁ ⟶ Spec (CommRingCat.of K)} {sX₂ : X₂ ⟶ Spec (CommRingCat.of K)}
    (e : X₁ ≅ X₂) (he : e.hom ≫ sX₂ = sX₁) {W₂ : X₂.Opens} {N : ℤ}
    (h : SupportVanishesLocally sX₂ W₂ N) :
    SupportVanishesLocally sX₁ (e.hom ⁻¹ᵁ W₂) N := by
  intro O₁ hO₁aff hO₁ hWO₁ n hn
  let O₂ : X₂.Opens := e.hom ''ᵁ O₁
  have hO₂aff : IsAffineOpen O₂ := e.hom.isAffineOpen_iff_of_isOpenImmersion.mpr hO₁aff
  have hWO_img : e.hom ''ᵁ (e.hom ⁻¹ᵁ W₂ ⊓ O₁) = W₂ ⊓ O₂ := by
    apply Opens.ext; ext y
    change (∃ x ∈ e.hom ⁻¹ᵁ W₂ ⊓ O₁, e.hom x = y) ↔ y ∈ W₂ ∧ ∃ x ∈ O₁, e.hom x = y
    constructor
    · rintro ⟨x, ⟨hxW, hxO⟩, rfl⟩
      exact ⟨hxW, x, hxO, rfl⟩
    · rintro ⟨hyW, x, hxO, rfl⟩
      exact ⟨x, ⟨hyW, hxO⟩, rfl⟩
  let eO : O₁.toScheme ≅ O₂.toScheme :=
    IsOpenImmersion.isoOfRangeEq (O₁.ι ≫ e.hom) O₂.ι (by
      have hr : (O₁.ι ≫ e.hom).opensRange = O₂.ι.opensRange := by
        rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
      exact (Scheme.Hom.coe_opensRange _).symm.trans
        ((congrArg (fun S : X₂.Opens => (S : Set X₂)) hr).trans (Scheme.Hom.coe_opensRange _)))
  let eWO : (e.hom ⁻¹ᵁ W₂ ⊓ O₁).toScheme ≅ (W₂ ⊓ O₂).toScheme :=
    IsOpenImmersion.isoOfRangeEq ((e.hom ⁻¹ᵁ W₂ ⊓ O₁).ι ≫ e.hom) (W₂ ⊓ O₂).ι (by
      have hr : ((e.hom ⁻¹ᵁ W₂ ⊓ O₁).ι ≫ e.hom).opensRange = (W₂ ⊓ O₂).ι.opensRange := by
        rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
          hWO_img]
      exact (Scheme.Hom.coe_opensRange _).symm.trans
        ((congrArg (fun S : X₂.Opens => (S : Set X₂)) hr).trans (Scheme.Hom.coe_opensRange _)))
  have hO₂ : Nonempty (FinAffineCover O₂.toScheme) :=
    ⟨pullbackCoverOfIso (Classical.choice hO₁) eO.symm⟩
  have hWO₂ : Nonempty (FinAffineCover (W₂ ⊓ O₂).toScheme) :=
    ⟨pullbackCoverOfIso (Classical.choice hWO₁) eWO.symm⟩
  have hvan₂ := h O₂ hO₂aff hO₂ hWO₂ n hn
  let iso := H_dR_support_iso
    (sX₁ := O₁.ι ≫ sX₁) (sX₂ := O₂.ι ≫ sX₂)
    (sU₁ := (e.hom ⁻¹ᵁ W₂ ⊓ O₁).ι ≫ sX₁) (sU₂ := (W₂ ⊓ O₂).ι ≫ sX₂)
    (j₁ := X₁.homOfLE (inf_le_right : e.hom ⁻¹ᵁ W₂ ⊓ O₁ ≤ O₁))
    (j₂ := X₂.homOfLE (inf_le_right : W₂ ⊓ O₂ ≤ O₂))
    (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
    eO eWO
    (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc, he])
    (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc, he])
    (by
      rw [← cancel_mono O₂.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
        IsOpenImmersion.isoOfRangeEq_hom_fac, IsOpenImmersion.isoOfRangeEq_hom_fac,
        ← Category.assoc, Scheme.homOfLE_ι])
    hO₁ hO₂ hWO₁ hWO₂ n
  exact @Equiv.subsingleton _ _ iso.symm.toEquiv hvan₂

/-- Affine open cover descent for `SupportVanishesLocally`. -/
theorem SupportVanishesLocally.of_affine_cover {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W : X.Opens} {m : ℕ} (V : Fin m → X.Opens)
    (hVaff : ∀ i, IsAffineOpen (V i)) (hcov : W ⊔ ⨆ i, V i = ⊤) {N : ℤ}
    (hloc : ∀ i, SupportVanishesLocally ((V i).ι ≫ sX) ((V i).ι ⁻¹ᵁ W) N) :
    SupportVanishesLocally sX W N := by
  intro O hOaff hO hWO n hn
  let WO : O.toScheme.Opens := O.ι ⁻¹ᵁ (W ⊓ O)
  let VO : Fin m → O.toScheme.Opens := fun i => O.ι ⁻¹ᵁ (V i ⊓ O)
  have hVOaff : ∀ i, IsAffineOpen (VO i) := fun i => by
    rw [← O.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
      Scheme.Opens.opensRange_ι, inf_eq_right.mpr inf_le_right]
    exact (hVaff i).inf hOaff
  have hVOcov : WO ⊔ ⨆ i, VO i = ⊤ := by
    apply Opens.ext; ext x
    refine ⟨fun _ => trivial, fun _ => ?_⟩
    have hx : (O.ι x : X) ∈ W ⊔ ⨆ i, V i := by rw [hcov]; trivial
    rcases hx with hxW | hxV
    · exact Or.inl ⟨hxW, x.2⟩
    · have hxV' : (O.ι x : X) ∈ ⨆ i, V i := hxV
      rw [Opens.mem_iSup] at hxV'
      obtain ⟨i, hi⟩ := hxV'
      exact Or.inr (Opens.mem_iSup.mpr ⟨i, hi, x.2⟩)
  let eWO := openPreimageIso (inf_le_right : W ⊓ O ≤ O)
  have hWO_cov : Nonempty (FinAffineCover WO.toScheme) :=
    ⟨pullbackCoverOfIso (Classical.choice hWO) eWO⟩
  have hvanO : Subsingleton (H_dR_support (j := WO.ι) (sX := O.ι ≫ sX) rfl hO hWO_cov n) := by
    refine H_dR_support_vanish_of_affine_cover (O.ι ≫ sX) VO hVOaff hVOcov hO hWO_cov N ?_ n hn
    intro O' hO'aff ⟨i, hO'le⟩ hO' hWO' d hd
    let A : X.Opens := O.ι ''ᵁ O'
    have hAaff : IsAffineOpen A := O.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hO'aff
    have hA_le_Vi : A ≤ V i := by
      intro x hx
      rcases hx with ⟨y, hy, rfl⟩
      exact (hO'le hy).1
    let OV : (V i).toScheme.Opens := (V i).ι ⁻¹ᵁ A
    have hOVaff : IsAffineOpen OV := by
      rw [← (V i).ι.isAffineOpen_iff_of_isOpenImmersion,
        Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
        inf_eq_right.mpr hA_le_Vi]
      exact hAaff
    let e1 : O'.toScheme ≅ OV.toScheme :=
      IsOpenImmersion.isoOfRangeEq (O'.ι ≫ O.ι) (OV.ι ≫ (V i).ι) (by
        have hr : (O'.ι ≫ O.ι).opensRange = (OV.ι ≫ (V i).ι).opensRange := by
          rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
            Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
            Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι,
            inf_eq_right.mpr hA_le_Vi]
        exact (Scheme.Hom.coe_opensRange _).symm.trans
          ((congrArg (fun S : X.Opens => (S : Set X)) hr).trans (Scheme.Hom.coe_opensRange _)))
    have hWO'_range : ((WO ⊓ O').ι ≫ O.ι).opensRange =
        (((V i).ι ⁻¹ᵁ W ⊓ OV).ι ≫ (V i).ι).opensRange := by
      rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι,
        Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι]
      apply Opens.ext; ext x
      change (∃ y : O.toScheme, ((O.ι y ∈ W ∧ O.ι y ∈ O) ∧ y ∈ O') ∧ O.ι y = x) ↔
        ∃ z : (V i).toScheme, ((V i).ι z ∈ W ∧ (V i).ι z ∈ A) ∧ (V i).ι z = x
      constructor
      · rintro ⟨y, ⟨⟨hyW, _⟩, hyO'⟩, rfl⟩
        exact ⟨⟨O.ι y, hA_le_Vi ⟨y, hyO', rfl⟩⟩, ⟨hyW, y, hyO', rfl⟩, rfl⟩
      · rintro ⟨z, ⟨hzW, y, hyO', hyz⟩, rfl⟩
        exact ⟨y, ⟨⟨hyz ▸ hzW, y.2⟩, hyO'⟩, hyz⟩
    let e2 : (WO ⊓ O').toScheme ≅ (((V i).ι ⁻¹ᵁ W) ⊓ OV).toScheme :=
      IsOpenImmersion.isoOfRangeEq ((WO ⊓ O').ι ≫ O.ι) ((((V i).ι ⁻¹ᵁ W) ⊓ OV).ι ≫ (V i).ι)
        ((Scheme.Hom.coe_opensRange _).symm.trans
          ((congrArg (fun S : X.Opens => (S : Set X)) hWO'_range).trans
            (Scheme.Hom.coe_opensRange _)))
    have hOV_cov : Nonempty (FinAffineCover OV.toScheme) :=
      ⟨pullbackCoverOfIso (Classical.choice hO') e1.symm⟩
    have hWOV_cov : Nonempty (FinAffineCover ((((V i).ι ⁻¹ᵁ W) ⊓ OV).toScheme)) :=
      ⟨pullbackCoverOfIso (Classical.choice hWO') e2.symm⟩
    have hvanV := hloc i OV hOVaff hOV_cov hWOV_cov d hd
    have he1_fac : e1.hom ≫ OV.ι ≫ (V i).ι = O'.ι ≫ O.ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    have he2_fac : e2.hom ≫ (((V i).ι ⁻¹ᵁ W) ⊓ OV).ι ≫ (V i).ι = (WO ⊓ O').ι ≫ O.ι :=
      IsOpenImmersion.isoOfRangeEq_hom_fac _ _ _
    let iso := H_dR_support_iso
      (sX₁ := O'.ι ≫ O.ι ≫ sX) (sX₂ := OV.ι ≫ (V i).ι ≫ sX)
      (sU₁ := (WO ⊓ O').ι ≫ O.ι ≫ sX) (sU₂ := (((V i).ι ⁻¹ᵁ W) ⊓ OV).ι ≫ (V i).ι ≫ sX)
      (j₁ := O.toScheme.homOfLE (inf_le_right : WO ⊓ O' ≤ O'))
      (j₂ := (V i).toScheme.homOfLE (inf_le_right : ((V i).ι ⁻¹ᵁ W) ⊓ OV ≤ OV))
      (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
      e1 e2
      (by
        calc e1.hom ≫ OV.ι ≫ (V i).ι ≫ sX
            = (e1.hom ≫ OV.ι ≫ (V i).ι) ≫ sX := by simp only [Category.assoc]
          _ = (O'.ι ≫ O.ι) ≫ sX := by rw [he1_fac]
          _ = O'.ι ≫ O.ι ≫ sX := Category.assoc _ _ _)
      (by
        calc e2.hom ≫ (((V i).ι ⁻¹ᵁ W) ⊓ OV).ι ≫ (V i).ι ≫ sX
            = (e2.hom ≫ (((V i).ι ⁻¹ᵁ W) ⊓ OV).ι ≫ (V i).ι) ≫ sX := by simp only [Category.assoc]
          _ = ((WO ⊓ O').ι ≫ O.ι) ≫ sX := by rw [he2_fac]
          _ = (WO ⊓ O').ι ≫ O.ι ≫ sX := Category.assoc _ _ _)
      (by
        rw [← cancel_mono (OV.ι ≫ (V i).ι), Category.assoc, Category.assoc,
          ← Category.assoc ((V i).toScheme.homOfLE _), Scheme.homOfLE_ι, he2_fac, he1_fac,
          ← Category.assoc, Scheme.homOfLE_ι])
      hO' hOV_cov hWO' hWOV_cov d
    exact @Equiv.subsingleton _ _ iso.symm.toEquiv hvanV
  let isoO := H_dR_support_iso
    (sX₁ := O.ι ≫ sX) (sX₂ := O.ι ≫ sX)
    (sU₁ := WO.ι ≫ O.ι ≫ sX) (sU₂ := (W ⊓ O).ι ≫ sX)
    (j₁ := WO.ι) (j₂ := X.homOfLE (inf_le_right : W ⊓ O ≤ O))
    rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (Iso.refl O.toScheme) eWO (Category.id_comp _)
    (by rw [← Category.assoc, openPreimageIso_hom_fac, Category.assoc])
    (by simp only [Iso.refl_hom, Category.comp_id]; exact openPreimageIso_hom_homOfLE _)
    hO hO hWO_cov hWO n
  exact @Equiv.subsingleton _ _ isoO.toEquiv hvanO

/-- Stratification (`W ≤ U ≤ X`) for `SupportVanishesLocally`. -/
theorem SupportVanishesLocally.of_strat {X : Scheme.{u}} [X.IsSeparated]
    {sX : X ⟶ Spec (CommRingCat.of K)} {W U : X.Opens} (hWU : W ≤ U)
    (hUcov : Nonempty (FinAffineCover U.toScheme)) {N : ℤ}
    (hXU : SupportVanishesLocally sX U N)
    (hUW : SupportVanishesLocally (U.ι ≫ sX) (U.ι ⁻¹ᵁ W) N) :
    SupportVanishesLocally sX W N := by
  intro O hOaff hO hWO n hn
  let CovU := Classical.choice hUcov
  have hUO_cov : Nonempty (FinAffineCover (U ⊓ O).toScheme) := by
    refine ⟨FinAffineCover.ofOpensFamily
      (fun i : Fin CovU.m => (U.ι ''ᵁ CovU.open_ i) ⊓ O)
      (fun i => inf_le_inf_right O
        ((U.ι.image_le_opensRange (CovU.open_ i)).trans_eq U.opensRange_ι))
      (fun i => (U.ι.isAffineOpen_iff_of_isOpenImmersion.mpr (CovU.isAffine i)).inf hOaff) ?_⟩
    apply Opens.ext; ext x
    change x ∈ ⨆ i : Fin CovU.m, (U.ι ''ᵁ CovU.open_ i) ⊓ O ↔ x ∈ U ⊓ O
    rw [Opens.mem_iSup]
    constructor
    · rintro ⟨i, ⟨y, _, rfl⟩, hxO⟩; exact ⟨y.2, hxO⟩
    · rintro ⟨hxU, hxO⟩
      let y0 : U.toScheme := ⟨x, hxU⟩
      have hy : y0 ∈ ⨆ i : Fin CovU.m, CovU.open_ i := by rw [CovU.covers]; trivial
      rw [Opens.mem_iSup] at hy
      obtain ⟨i, hi⟩ := hy
      exact ⟨i, ⟨y0, hi, rfl⟩, hxO⟩
  have h1 : Subsingleton (H_dR_support (j := X.homOfLE (inf_le_right : U ⊓ O ≤ O))
      (sX := O.ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hO hUO_cov n) :=
    hXU O hOaff hO hUO_cov n hn
  have h2 : Subsingleton (H_dR_support (j := X.homOfLE (inf_le_inf_right O hWU : W ⊓ O ≤ U ⊓ O))
      (sX := (U ⊓ O).ι ≫ sX) (by rw [← Category.assoc, Scheme.homOfLE_ι]) hUO_cov hWO n) := by
    let UO : U.toScheme.Opens := U.ι ⁻¹ᵁ (U ⊓ O)
    let eUO := openPreimageIso (inf_le_left : U ⊓ O ≤ U)
    let eWO_U := openPreimageIso ((inf_le_inf_right O hWU).trans inf_le_left : W ⊓ O ≤ U)
    have hWO_eq : (U.ι ⁻¹ᵁ W) ⊓ UO = U.ι ⁻¹ᵁ (W ⊓ O) := by
      apply Opens.ext; ext y
      change (y.1 ∈ W ∧ (y.1 ∈ U ∧ y.1 ∈ O)) ↔ y.1 ∈ W ∧ y.1 ∈ O
      exact ⟨fun ⟨hw, _, ho⟩ => ⟨hw, ho⟩, fun ⟨hw, ho⟩ => ⟨hw, y.2, ho⟩⟩
    have hUO_cov' : Nonempty (FinAffineCover UO.toScheme) :=
      ⟨pullbackCoverOfIso (Classical.choice hUO_cov) eUO⟩
    have hWO_cov' : Nonempty (FinAffineCover (((U.ι ⁻¹ᵁ W) ⊓ UO).toScheme)) :=
      ⟨pullbackCoverOfIso (Classical.choice hWO) ((U.toScheme.isoOfEq hWO_eq).trans eWO_U)⟩
    let Vcov : Fin CovU.m → UO.toScheme.Opens := fun i => UO.ι ⁻¹ᵁ (CovU.open_ i ⊓ UO)
    have hVcov_aff : ∀ i, IsAffineOpen (Vcov i) := fun i => by
      have hUOaff : IsAffineOpen (CovU.open_ i ⊓ UO) := by
        rw [← U.ι.isAffineOpen_iff_of_isOpenImmersion]
        have himg : U.ι ''ᵁ (CovU.open_ i ⊓ UO) = (U.ι ''ᵁ CovU.open_ i) ⊓ O := by
          apply Opens.ext; ext x
          change (∃ y : U, (y ∈ CovU.open_ i ∧ (y.1 ∈ U ∧ y.1 ∈ O)) ∧ y.1 = x) ↔
            (∃ y : U, y ∈ CovU.open_ i ∧ y.1 = x) ∧ x ∈ O
          constructor
          · rintro ⟨y, ⟨hy1, _, hyO⟩, rfl⟩; exact ⟨⟨y, hy1, rfl⟩, hyO⟩
          · rintro ⟨⟨y, hy1, rfl⟩, hyO⟩; exact ⟨y, ⟨hy1, y.2, hyO⟩, rfl⟩
        rw [himg]
        exact (U.ι.isAffineOpen_iff_of_isOpenImmersion.mpr (CovU.isAffine i)).inf hOaff
      rw [← UO.ι.isAffineOpen_iff_of_isOpenImmersion, Scheme.Hom.image_preimage_eq_opensRange_inf,
        Scheme.Opens.opensRange_ι, inf_eq_right.mpr inf_le_right]
      exact hUOaff
    let W_UO : UO.toScheme.Opens := UO.ι ⁻¹ᵁ ((U.ι ⁻¹ᵁ W) ⊓ UO)
    have hVcov_top : W_UO ⊔ ⨆ i, Vcov i = ⊤ := by
      apply Opens.ext; ext y
      refine ⟨fun _ => trivial, fun _ => Or.inr ?_⟩
      have hy : (UO.ι y : U.toScheme) ∈ ⨆ i : Fin CovU.m, CovU.open_ i := by
        rw [CovU.covers]; trivial
      rw [Opens.mem_iSup] at hy
      obtain ⟨i, hi⟩ := hy
      exact Opens.mem_iSup.mpr ⟨i, hi, y.2⟩
    let eW_UO := openPreimageIso (inf_le_right : (U.ι ⁻¹ᵁ W) ⊓ UO ≤ UO)
    have hW_UO_cov : Nonempty (FinAffineCover W_UO.toScheme) :=
      ⟨pullbackCoverOfIso (Classical.choice hWO_cov') eW_UO⟩
    have hvan_UO : Subsingleton (H_dR_support (j := W_UO.ι) (sX := UO.ι ≫ U.ι ≫ sX)
        rfl hUO_cov' hW_UO_cov n) := by
      refine H_dR_support_vanish_of_affine_cover (UO.ι ≫ U.ι ≫ sX) Vcov hVcov_aff hVcov_top
        hUO_cov' hW_UO_cov N ?_ n hn
      intro O' hO'aff _ hO' hWO' d hd
      let O_U : U.toScheme.Opens := UO.ι ''ᵁ O'
      have hO_Uaff : IsAffineOpen O_U := UO.ι.isAffineOpen_iff_of_isOpenImmersion.mpr hO'aff
      have hWO'_img : UO.ι ''ᵁ (W_UO ⊓ O') = (U.ι ⁻¹ᵁ W) ⊓ O_U := by
        apply Opens.ext; ext y
        change (∃ z : UO, ((z.1 ∈ U.ι ⁻¹ᵁ W ∧ z.1 ∈ UO) ∧ z ∈ O') ∧ z.1 = y) ↔
          y ∈ U.ι ⁻¹ᵁ W ∧ ∃ z : UO, z ∈ O' ∧ z.1 = y
        constructor
        · rintro ⟨z, ⟨⟨hzW, _⟩, hzO'⟩, rfl⟩; exact ⟨hzW, z, hzO', rfl⟩
        · rintro ⟨hyW, z, hzO', rfl⟩; exact ⟨z, ⟨⟨hyW, z.2⟩, hzO'⟩, rfl⟩
      let eO' : O'.toScheme ≅ O_U.toScheme :=
        IsOpenImmersion.isoOfRangeEq (O'.ι ≫ UO.ι) O_U.ι (by
          have hr : (O'.ι ≫ UO.ι).opensRange = O_U.ι.opensRange := by
            rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι]
          exact (Scheme.Hom.coe_opensRange _).symm.trans
            ((congrArg (fun S : U.toScheme.Opens => (S : Set U)) hr).trans
              (Scheme.Hom.coe_opensRange _)))
      let eWO' : (W_UO ⊓ O').toScheme ≅ (((U.ι ⁻¹ᵁ W) ⊓ O_U).toScheme) :=
        IsOpenImmersion.isoOfRangeEq ((W_UO ⊓ O').ι ≫ UO.ι) (((U.ι ⁻¹ᵁ W) ⊓ O_U).ι) (by
          have hr : ((W_UO ⊓ O').ι ≫ UO.ι).opensRange = (((U.ι ⁻¹ᵁ W) ⊓ O_U).ι).opensRange := by
            rw [Scheme.Hom.opensRange_comp, Scheme.Opens.opensRange_ι, Scheme.Opens.opensRange_ι,
              hWO'_img]
          exact (Scheme.Hom.coe_opensRange _).symm.trans
            ((congrArg (fun S : U.toScheme.Opens => (S : Set U)) hr).trans
              (Scheme.Hom.coe_opensRange _)))
      have hO_Ucov : Nonempty (FinAffineCover O_U.toScheme) :=
        ⟨pullbackCoverOfIso (Classical.choice hO') eO'.symm⟩
      have hWO_Ucov : Nonempty (FinAffineCover (((U.ι ⁻¹ᵁ W) ⊓ O_U).toScheme)) :=
        ⟨pullbackCoverOfIso (Classical.choice hWO') eWO'.symm⟩
      have hvanU := hUW O_U hO_Uaff hO_Ucov hWO_Ucov d hd
      let iso := H_dR_support_iso
        (sX₁ := O'.ι ≫ UO.ι ≫ U.ι ≫ sX) (sX₂ := O_U.ι ≫ U.ι ≫ sX)
        (sU₁ := (W_UO ⊓ O').ι ≫ UO.ι ≫ U.ι ≫ sX) (sU₂ := ((U.ι ⁻¹ᵁ W) ⊓ O_U).ι ≫ U.ι ≫ sX)
        (j₁ := UO.toScheme.homOfLE (inf_le_right : W_UO ⊓ O' ≤ O'))
        (j₂ := U.toScheme.homOfLE (inf_le_right : (U.ι ⁻¹ᵁ W) ⊓ O_U ≤ O_U))
        (by rw [← Category.assoc, Scheme.homOfLE_ι]) (by rw [← Category.assoc, Scheme.homOfLE_ι])
        eO' eWO'
        (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc])
        (by rw [← Category.assoc, IsOpenImmersion.isoOfRangeEq_hom_fac, Category.assoc])
        (by
          rw [← cancel_mono O_U.ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
            IsOpenImmersion.isoOfRangeEq_hom_fac, IsOpenImmersion.isoOfRangeEq_hom_fac,
            ← Category.assoc, Scheme.homOfLE_ι])
        hO' hO_Ucov hWO' hWO_Ucov d
      exact @Equiv.subsingleton _ _ iso.symm.toEquiv hvanU
    let eW_to : W_UO.toScheme ≅ (W ⊓ O).toScheme :=
      eW_UO.trans ((U.toScheme.isoOfEq hWO_eq).trans eWO_U)
    have heW_to_fac : eW_to.hom ≫ (W ⊓ O).ι = W_UO.ι ≫ UO.ι ≫ U.ι := by
      dsimp only [eW_to]
      rw [Iso.trans_hom, Iso.trans_hom, Category.assoc, Category.assoc,
        openPreimageIso_hom_fac, Scheme.isoOfEq_hom_ι_assoc, openPreimageIso_hom_fac_assoc]
    let isoAll := H_dR_support_iso
      (sX₁ := UO.ι ≫ U.ι ≫ sX) (sX₂ := (U ⊓ O).ι ≫ sX)
      (sU₁ := W_UO.ι ≫ UO.ι ≫ U.ι ≫ sX) (sU₂ := (W ⊓ O).ι ≫ sX)
      (j₁ := W_UO.ι) (j₂ := X.homOfLE (inf_le_inf_right O hWU : W ⊓ O ≤ U ⊓ O))
      rfl (by rw [← Category.assoc, Scheme.homOfLE_ι])
      eUO eW_to
      (by rw [← Category.assoc, openPreimageIso_hom_fac, Category.assoc])
      (by rw [← Category.assoc, heW_to_fac, Category.assoc, Category.assoc])
      (by
        rw [← cancel_mono (U ⊓ O).ι, Category.assoc, Category.assoc, Scheme.homOfLE_ι,
          heW_to_fac, openPreimageIso_hom_fac])
      hUO_cov' hUO_cov hW_UO_cov hWO n
    exact @Equiv.subsingleton _ _ isoAll.toEquiv hvan_UO
  have hcomp : X.homOfLE (inf_le_inf_right O hWU : W ⊓ O ≤ U ⊓ O) ≫
      X.homOfLE (inf_le_right : U ⊓ O ≤ O) =
      X.homOfLE (inf_le_right : W ⊓ O ≤ O) := by
    rw [← cancel_mono O.ι, Category.assoc, Scheme.homOfLE_ι, Scheme.homOfLE_ι, Scheme.homOfLE_ι]
  have hstrat := H_dR_support_vanish_of_strat
    (j := X.homOfLE (inf_le_right : U ⊓ O ≤ O))
    (i := X.homOfLE (inf_le_inf_right O hWU : W ⊓ O ≤ U ⊓ O))
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    (by rw [← Category.assoc, Scheme.homOfLE_ι])
    hO hUO_cov hWO n h1 h2
  have haux : ∀ (f : (W ⊓ O).toScheme ⟶ O.toScheme)
      (hf : f ≫ O.ι ≫ sX = (W ⊓ O).ι ≫ sX),
      X.homOfLE (inf_le_inf_right O hWU : W ⊓ O ≤ U ⊓ O) ≫
        X.homOfLE (inf_le_right : U ⊓ O ≤ O) = f →
      Subsingleton (H_dR_support (j := f) (sX := O.ι ≫ sX) hf hO hWO n) := by
    intro f hf hfeq; subst hfeq; exact hstrat
  exact haux _ _ hcomp

end LocalEngine1Proof

end FptCech

end

universe u

theorem solution : FptCech.PurityAffine3LocalEngine1Bundle.{u} where
  SupportVanishesLocally_mono := FptCech.SupportVanishesLocally.mono
  SupportVanishesLocally_congr := FptCech.SupportVanishesLocally.congr
  SupportVanishesLocally_global := FptCech.SupportVanishesLocally.global
  SupportVanishesLocally_top := FptCech.SupportVanishesLocally.top
  SupportVanishesLocally_of_iso := FptCech.SupportVanishesLocally.of_iso
  SupportVanishesLocally_of_affine_cover := FptCech.SupportVanishesLocally.of_affine_cover
  SupportVanishesLocally_of_strat := FptCech.SupportVanishesLocally.of_strat
