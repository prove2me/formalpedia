-- Prove2me | solution 1 for WeilConjectures.Etale.localHenselization_isDomain_and_isIntegrallyClosed
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T21:00:47.076184+00:00
-- url     : https://prove2.me/submissions/f508d6e5-5373-432f-afd7-3797aab16b92

import Mathlib
import Definitions.hex_67.hex_11.Def_WeilConjectures_ArtinApprox_AlgPSUnivHeavy2
import Theorems.hex_29.hex_26.Thm_Algebra_Etale_isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.localHenselization_isDomain_and_isIntegrallyClosed`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

open private WeilConjectures.Etale.IndEtalePresentation.etaleMorphismProperty WeilConjectures.Etale.IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private IndEtalePresentation.etaleMorphismProperty IndEtalePresentation.etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

universe u

variable {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]

attribute [instance] IndEtalePresentation.categoryIndex IndEtalePresentation.filteredIndex

namespace IndEtalePresentation
open private etaleMorphismProperty etalePreIndSpreads from Definitions.hex_3d.hex_39.Def_FiniteFields_Etale_IndEtale

private instance instSolutionAux1 : etaleMorphismProperty.IsStableUnderCobaseChange :=
  (RingHom.isStableUnderCobaseChange_toMorphismProperty_iff (P := RingHom.Etale)).mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux2 : MorphismProperty.PreIndSpreads.{u} etaleMorphismProperty.{u} :=
  etalePreIndSpreads

private instance instSolutionAux3 : etaleMorphismProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

end IndEtalePresentation

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.EtaleAlg WeilConjectures.Etale.LargeIndex WeilConjectures.Etale.etaleForget WeilConjectures.Etale.etaleProperty WeilConjectures.Etale.etale_right_of_comp WeilConjectures.Etale.largeIndex_essentiallySmall WeilConjectures.Etale.targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private EtaleAlg LargeIndex etaleForget etaleProperty etale_right_of_comp largeIndex_essentiallySmall targetUnder from Definitions.hex_23.hex_a2.Def_FiniteFields_Etale_AlgebraicHenselization

universe u

private instance instSolutionAux4 : etaleProperty.IsStableUnderComposition where
  comp_mem f g hf hg := RingHom.Etale.stableUnderComposition f.hom g.hom hf hg

private instance instSolutionAux5 : etaleProperty.IsStableUnderCobaseChange :=
  RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
    RingHom.Etale.isStableUnderBaseChange

private instance instSolutionAux6 : etaleProperty.ContainsIdentities where
  id_mem X := RingHom.Etale.containsIdentities X

private instance instSolutionAux7 : etaleProperty.RespectsIso :=
  RingHom.toMorphismProperty_respectsIso_iff.mp RingHom.Etale.respectsIso

private instance instSolutionAux8 : etaleProperty.HasOfPrecompProperty etaleProperty where
  of_precomp f g hf hfg := etale_right_of_comp f.hom g.hom hf hfg

variable {A C : Type u} [CommRing A] [CommRing C]

variable {D : Type u} [CommRing D]

variable {B : Type u} [CommRing B]

end WeilConjectures.Etale
end

end

section

open private WeilConjectures.Etale.Henselization.S WeilConjectures.Etale.Henselization.algebra_S WeilConjectures.Etale.Henselization.commRing_S WeilConjectures.Etale.Henselization.idealJ WeilConjectures.Etale.Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option linter.style.haveILetI false

open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct

namespace WeilConjectures.Etale
open private Henselization.S Henselization.algebra_S Henselization.commRing_S Henselization.idealJ Henselization.submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair


universe u

variable {A C : Type u} [CommRing A] [CommRing C]

end WeilConjectures.Etale

namespace WeilConjectures.Etale.Henselization
open private S algebra_S commRing_S idealJ submersivePresentationS from Definitions.hex_25.hex_8c.Def_WeilConjectures_Etale_HenselizationPair

open WeilConjectures.Etale

universe u

section Criterion

open Polynomial
open MvPolynomial Ideal Quotient Algebra

variable {R : Type u} [CommRing R] (f : R[X])

private instance instSolutionAux9 : IsStandardSmoothOfRelativeDimension 0 R (S f) := by
  unfold S
  constructor
  use (Fin 2), (Fin 2), inferInstance, inferInstance, (submersivePresentationS f)
  simp [Presentation.dimension]

end Criterion

end WeilConjectures.Etale.Henselization
end

end

section

set_option autoImplicit false

noncomputable section

universe u v

open CategoryTheory Limits
open scoped Polynomial
open IsLocalRing
open WeilConjectures.Etale.Henselization

namespace WeilConjectures.Etale

private def localNormal_commAlgForgetIso (R : Type u) [sourceInstance001 : CommRing R] :
    (commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
        Under.forget (CommRingCat.of R) ⋙ forget CommRingCat.{u} ≅
      forget (CommAlgCat.{u} R) :=
  NatIso.ofComponents (fun _ ↦ Iso.refl _) (fun _ ↦ rfl)

private instance localNormal_preservesUnderlying (R : Type u) [sourceInstance002 : CommRing R]
    {J : Type u} [sourceInstance003 : SmallCategory J] [sourceInstance004 : IsFiltered J] :
    PreservesColimitsOfShape J (forget (CommAlgCat.{u} R)) := by
  let connectedIndex : IsConnected J := IsFiltered.isConnected J
  let preservesUnder : PreservesColimitsOfShape J (Under.forget (CommRingCat.of R)) :=
    Under.preservesColimitsOfShape_forget_of_isConnected
  let preservesComposite : PreservesColimitsOfShape J
      ((commAlgCatEquivUnder (CommRingCat.of R)).functor ⋙
        Under.forget (CommRingCat.of R) ⋙ forget CommRingCat.{u}) := inferInstance
  exact preservesColimitsOfShape_of_natIso (localNormal_commAlgForgetIso R)

private theorem localNormal_cocone_apply {R : Type u} [sourceInstance005 : CommRing R]
    {X : CommAlgCat.{u} R} {J : Type u} [sourceInstance006 : SmallCategory J]
    (P : ColimitPresentation J X) {i j : J} (f : i ⟶ j) (x : P.diag.obj i) :
    (P.ι.app j).hom ((P.diag.map f).hom x) = (P.ι.app i).hom x :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (P.w f)) x

private theorem localNormal_diag_map_id_apply {R : Type u} [sourceInstance007 : CommRing R]
    {X : CommAlgCat.{u} R} {J : Type u} [sourceInstance008 : SmallCategory J]
    (P : ColimitPresentation J X) (i : J) (x : P.diag.obj i) :
    (P.diag.map (𝟙 i)).hom x = x :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (P.diag.map_id i)) x

private theorem localNormal_diag_map_comp_apply {R : Type u} [sourceInstance009 : CommRing R]
    {X : CommAlgCat.{u} R} {J : Type u} [sourceInstance010 : SmallCategory J]
    (P : ColimitPresentation J X) {i j k : J} (f : i ⟶ j) (g : j ⟶ k)
    (x : P.diag.obj i) :
    (P.diag.map (f ≫ g)).hom x = (P.diag.map g).hom ((P.diag.map f).hom x) :=
  DFunLike.congr_fun (congrArg CommAlgCat.Hom.hom (P.diag.map_comp f g)) x

namespace LocalNormalLocalization

variable {R S : Type u} [sourceInstance011 : CommRing R] [sourceInstance012 : CommRing S] [sourceInstance013 : Algebra R S]
variable {ι : Type u} [sourceInstance014 : SmallCategory ι] (P : ColimitPresentation ι (CommAlgCat.of R S))

private noncomputable abbrev contractionIdeal (p : Ideal S) (i : ι) : Ideal (P.diag.obj i) :=
  p.comap (P.ι.app i).hom.toRingHom

private instance contractionIdeal_isPrime (p : Ideal S) [sourceInstance015 : p.IsPrime] (i : ι) :
    (contractionIdeal P p i).IsPrime :=
  Ideal.IsPrime.comap _

private theorem contractionIdeal_comap_diag (p : Ideal S) {i j : ι} (f : i ⟶ j) :
    (contractionIdeal P p j).comap (P.diag.map f).hom.toRingHom = contractionIdeal P p i := by
  symm
  ext r
  change (P.ι.app i).hom r ∈ p ↔ (P.ι.app j).hom ((P.diag.map f).hom r) ∈ p
  rw [localNormal_cocone_apply P f r]

variable (p : Ideal S) [sourceInstance016 : p.IsPrime]

private noncomputable def localizationDiag : ι ⥤ CommRingCat.{u} where
  obj i := .of (Localization.AtPrime (contractionIdeal P p i))
  map {i j} f := CommRingCat.ofHom <| Localization.localRingHom _ _
    (P.diag.map f).hom.toRingHom (contractionIdeal_comap_diag P p f).symm
  map_id i := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨⟨r, s, hs⟩, rfl⟩ := IsLocalization.mk'_surjective
      (contractionIdeal P p i).primeCompl x
    rw [CommRingCat.hom_ofHom, CommRingCat.hom_id, RingHom.id_apply,
      Localization.localRingHom_mk']
    exact congrArg₂ (IsLocalization.mk' _) (localNormal_diag_map_id_apply P i r)
      (Subtype.ext (localNormal_diag_map_id_apply P i s))
  map_comp {i j k} f g := by
    apply CommRingCat.hom_ext
    refine RingHom.ext fun x ↦ ?_
    obtain ⟨⟨r, s, hs⟩, rfl⟩ := IsLocalization.mk'_surjective
      (contractionIdeal P p i).primeCompl x
    rw [CommRingCat.hom_ofHom, CommRingCat.hom_comp, CommRingCat.hom_ofHom,
      CommRingCat.hom_ofHom, Localization.localRingHom_mk', RingHom.comp_apply,
      Localization.localRingHom_mk', Localization.localRingHom_mk']
    exact congrArg₂ (IsLocalization.mk' _) (localNormal_diag_map_comp_apply P f g r)
      (Subtype.ext (localNormal_diag_map_comp_apply P f g s))

private noncomputable def localizationCocone : Cocone (localizationDiag P p) where
  pt := .of (Localization.AtPrime p)
  ι :=
    { app i := CommRingCat.ofHom <|
        Localization.localRingHom (contractionIdeal P p i) p (P.ι.app i).hom.toRingHom rfl
      naturality {i j} f := by
        apply CommRingCat.hom_ext
        refine RingHom.ext fun (x : Localization.AtPrime (contractionIdeal P p i)) ↦ ?_
        obtain ⟨⟨r, s, hs⟩, rfl⟩ := IsLocalization.mk'_surjective
          (contractionIdeal P p i).primeCompl x
        change (Localization.localRingHom (contractionIdeal P p j) p (P.ι.app j).hom.toRingHom rfl)
            ((Localization.localRingHom (contractionIdeal P p i) (contractionIdeal P p j)
              (P.diag.map f).hom.toRingHom (contractionIdeal_comap_diag P p f).symm)
                (IsLocalization.mk' _ r ⟨s, hs⟩)) =
          (Localization.localRingHom (contractionIdeal P p i) p (P.ι.app i).hom.toRingHom rfl)
            (IsLocalization.mk' _ r ⟨s, hs⟩)
        rw [Localization.localRingHom_mk', Localization.localRingHom_mk',
          Localization.localRingHom_mk']
        exact congrArg₂ (IsLocalization.mk' _)
          (localNormal_cocone_apply P f r)
          (Subtype.ext (localNormal_cocone_apply P f s)) }

private theorem localizationCocone_ι_app_apply (i : ι) (x : Localization.AtPrime (contractionIdeal P p i)) :
    ((localizationCocone P p).ι.app i).hom x =
      Localization.localRingHom (contractionIdeal P p i) p (P.ι.app i).hom.toRingHom rfl x :=
  rfl

variable [sourceInstance017 : IsFiltered ι]

private theorem exists_localizationCocone_ι_app_eq (z : Localization.AtPrime p) :
    ∃ (i : ι) (zᵢ : Localization.AtPrime (contractionIdeal P p i)),
      ((localizationCocone P p).ι.app i).hom zᵢ = z := by
  obtain ⟨⟨s, u, hu⟩, rfl⟩ := IsLocalization.mk'_surjective p.primeCompl z
  obtain ⟨i₁, s₀, hs₀⟩ := Concrete.isColimit_exists_rep _ P.isColimit s
  obtain ⟨i₂, u₀, hu₀⟩ := Concrete.isColimit_exists_rep _ P.isColimit u
  let i : ι := IsFiltered.max i₁ i₂
  let s' : P.diag.obj i := (P.diag.map (IsFiltered.leftToMax i₁ i₂)).hom s₀
  let u' : P.diag.obj i := (P.diag.map (IsFiltered.rightToMax i₁ i₂)).hom u₀
  have hs' : (P.ι.app i).hom s' = s :=
    (localNormal_cocone_apply P (IsFiltered.leftToMax i₁ i₂) s₀).trans hs₀
  have hu' : (P.ι.app i).hom u' = u :=
    (localNormal_cocone_apply P (IsFiltered.rightToMax i₁ i₂) u₀).trans hu₀
  have hu'_mem : u' ∈ (contractionIdeal P p i).primeCompl := fun hmem ↦ hu (hu' ▸ hmem)
  refine ⟨i, IsLocalization.mk' _ s' ⟨u', hu'_mem⟩, ?_⟩
  change Localization.localRingHom (contractionIdeal P p i) p (P.ι.app i).hom.toRingHom rfl
    (IsLocalization.mk' _ s' ⟨u', hu'_mem⟩) = _
  rw [Localization.localRingHom_mk']
  exact congrArg₂ (IsLocalization.mk' _) hs' (Subtype.ext hu')

private theorem exists_localizationDiag_map_eq (i : ι)
    (x y : Localization.AtPrime (contractionIdeal P p i))
    (hxy : ((localizationCocone P p).ι.app i).hom x = ((localizationCocone P p).ι.app i).hom y) :
    ∃ (k : ι) (f : i ⟶ k),
      ((localizationDiag P p).map f).hom x = ((localizationDiag P p).map f).hom y := by
  simp only [localizationCocone_ι_app_apply] at hxy
  obtain ⟨⟨r₁, s₁, hs₁⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (contractionIdeal P p i).primeCompl x
  obtain ⟨⟨r₂, s₂, hs₂⟩, rfl⟩ :=
    IsLocalization.mk'_surjective (contractionIdeal P p i).primeCompl y
  rw [Localization.localRingHom_mk', Localization.localRingHom_mk'] at hxy
  obtain ⟨⟨c, hcp⟩, hc⟩ := (IsLocalization.eq (S := Localization.AtPrime p)).mp hxy
  obtain ⟨k₀, c₀, hc₀⟩ := Concrete.isColimit_exists_rep _ P.isColimit c
  let l : i ⟶ IsFiltered.max i k₀ := IsFiltered.leftToMax i k₀
  let c' : P.diag.obj (IsFiltered.max i k₀) := (P.diag.map (IsFiltered.rightToMax i k₀)).hom c₀
  have hkey :
      (P.ι.app _).hom (c' * ((P.diag.map l).hom s₂ * (P.diag.map l).hom r₁)) =
        (P.ι.app _).hom (c' * ((P.diag.map l).hom s₁ * (P.diag.map l).hom r₂)) := by
    simp only [map_mul, localNormal_cocone_apply, c', hc₀]
    exact hc
  obtain ⟨k, g, hkeq⟩ := (IsColimit.eq_iff' P.isColimit _ _).mp hkey
  have hck : (P.ι.app k).hom ((P.diag.map g).hom c') = c := by
    rw [localNormal_cocone_apply, localNormal_cocone_apply, hc₀]
  have hck_mem : (P.diag.map g).hom c' ∈ (contractionIdeal P p k).primeCompl :=
    fun hmem ↦ hcp (hck ▸ hmem)
  refine ⟨k, l ≫ g, ?_⟩
  change Localization.localRingHom (contractionIdeal P p i) (contractionIdeal P p k)
      (P.diag.map (l ≫ g)).hom.toRingHom (contractionIdeal_comap_diag P p (l ≫ g)).symm
      (IsLocalization.mk' _ r₁ ⟨s₁, hs₁⟩) =
    Localization.localRingHom (contractionIdeal P p i) (contractionIdeal P p k)
      (P.diag.map (l ≫ g)).hom.toRingHom (contractionIdeal_comap_diag P p (l ≫ g)).symm
      (IsLocalization.mk' _ r₂ ⟨s₂, hs₂⟩)
  rw [Localization.localRingHom_mk', Localization.localRingHom_mk', IsLocalization.eq]
  refine ⟨⟨(P.diag.map g).hom c', hck_mem⟩, ?_⟩
  have hkeq' : (P.diag.map g).hom (c' * ((P.diag.map l).hom s₂ * (P.diag.map l).hom r₁)) =
      (P.diag.map g).hom (c' * ((P.diag.map l).hom s₁ * (P.diag.map l).hom r₂)) := hkeq
  simp only [map_mul, ← localNormal_diag_map_comp_apply P] at hkeq'
  exact hkeq'

private noncomputable def isColimitLocalizationCocone : IsColimit (localizationCocone P p) := by
  letI reflectsUnderlying : ReflectsColimit (localizationDiag P p) (forget CommRingCat.{u}) :=
    reflectsColimit_of_reflectsIsomorphisms _ _
  exact isColimitOfReflects (forget CommRingCat.{u}) <|
    Types.FilteredColimit.isColimitOf' _ _
      (fun z ↦ (exists_localizationCocone_ι_app_eq P p z).imp
        fun _ h ↦ h.imp fun _ hzᵢ ↦ hzᵢ.symm)
      (fun i x y hxy ↦ exists_localizationDiag_map_eq P p i x y hxy)

end LocalNormalLocalization

private theorem localNormal_finite_representatives
    {J : Type u} [sourceInstance018 : SmallCategory J] [sourceInstance019 : IsFiltered J]
    {F : J ⥤ CommRingCat.{u}} {c : Cocone F} (hc : IsColimit c)
    {K : Type v} [sourceInstance020 : Fintype K] (x : K → c.pt) :
    ∃ (j : J) (xj : K → F.obj j), ∀ i, (c.ι.app j).hom (xj i) = x i := by
  classical
  choose j xj hxj using fun i ↦
    Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves (forget CommRingCat.{u}) hc) (x i)
  let s : Finset J := Finset.univ.image j
  let q : J := IsFiltered.sup s ∅
  let m (i : K) : j i ⟶ q := IsFiltered.toSup s ∅ (by simp [s])
  refine ⟨q, fun i ↦ (F.map (m i)).hom (xj i), fun i ↦ ?_⟩
  exact (ConcreteCategory.congr_hom (c.w (m i)) (xj i)).trans (hxj i)

private theorem localNormal_ringCocone_apply
    {J : Type u} [sourceInstance021 : SmallCategory J] {F : J ⥤ CommRingCat.{u}}
    (c : Cocone F) {i j : J} (f : i ⟶ j) (x : F.obj i) :
    (c.ι.app j).hom ((F.map f).hom x) = (c.ι.app i).hom x :=
  ConcreteCategory.congr_hom (c.w f) x

private theorem localNormal_filtered_domain
    {J : Type u} [sourceInstance022 : SmallCategory J] [sourceInstance023 : IsFiltered J]
    {F : J ⥤ CommRingCat.{u}} {c : Cocone F} (hc : IsColimit c)
    [hDomain : ∀ i, IsDomain (F.obj i)] : IsDomain c.pt := by
  let stageNontrivial : ∀ i, Nontrivial (F.obj i) := fun i ↦ by
    let stageDomainAtI : IsDomain (F.obj i) := hDomain i
    infer_instance
  let targetNontrivial : Nontrivial c.pt :=
    CommRingCat.FilteredColimits.nontrivial hc
  let targetNoZeroDivisors : NoZeroDivisors c.pt := by
    constructor
    intro a b hab
    obtain ⟨j, xj, hxj⟩ := localNormal_finite_representatives hc (![a, b])
    have ha : (c.ι.app j).hom (xj 0) = a := by simpa using hxj 0
    have hb : (c.ι.app j).hom (xj 1) = b := by simpa using hxj 1
    have heq : (c.ι.app j).hom (xj 0 * xj 1) = (c.ι.app j).hom 0 := by
      rw [map_mul, ha, hb, hab, map_zero]
    obtain ⟨k, t, ht⟩ := (hc.eq_iff' (xj 0 * xj 1) 0).mp heq
    let stageDomainAtK : IsDomain (F.obj k) := hDomain k
    have hprod : (F.map t).hom (xj 0) * (F.map t).hom (xj 1) = 0 := by
      simpa only [map_mul, map_zero] using ht
    rcases mul_eq_zero.mp hprod with hzero | hzero
    · left
      calc
        a = (c.ι.app j).hom (xj 0) := ha.symm
        _ = (c.ι.app k).hom ((F.map t).hom (xj 0)) :=
          (localNormal_ringCocone_apply c t _).symm
        _ = 0 := by rw [hzero, map_zero]
    · right
      calc
        b = (c.ι.app j).hom (xj 1) := hb.symm
        _ = (c.ι.app k).hom ((F.map t).hom (xj 1)) :=
          (localNormal_ringCocone_apply c t _).symm
        _ = 0 := by rw [hzero, map_zero]
  exact NoZeroDivisors.to_isDomain _

private theorem localNormal_homogeneous_natural
    {A B : Type*} [sourceInstance024 : CommRing A] [sourceInstance025 : CommRing B] (f : A →+* B)
    (p : A[X]) (n : ℕ) (a b : A) :
    f (MvPolynomial.eval (![a, b]) (p.homogenize n)) =
      MvPolynomial.eval (![f a, f b]) ((p.map f).homogenize n) := by
  have hvec : (⇑f ∘ ![a, b]) = ![f a, f b] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.map_eval, ← Polynomial.homogenize_map, hvec]

private theorem localNormal_clear_denominators
    {A : Type*} [sourceInstance026 : CommRing A] [sourceInstance027 : IsDomain A] (p : A[X]) (hp : p.Monic)
    (a b : A) (hb : b ≠ 0) :
    MvPolynomial.eval (![a, b]) (p.homogenize p.natDegree) = 0 ↔
      p.eval₂ (algebraMap A (FractionRing A))
        (algebraMap A (FractionRing A) a / algebraMap A (FractionRing A) b) = 0 := by
  let f : A →+* FractionRing A := algebraMap A (FractionRing A)
  have hfb : f b ≠ 0 := by
    intro h
    apply hb
    exact (IsFractionRing.injective A (FractionRing A))
      (h.trans (map_zero f).symm)
  have he :
      f (MvPolynomial.eval (![a, b]) (p.homogenize p.natDegree)) =
        p.eval₂ f (f a / f b) * f b ^ p.natDegree := by
    rw [localNormal_homogeneous_natural]
    have hdeg : (p.map f).natDegree ≤ p.natDegree := (hp.natDegree_map f).le
    have hEval := Polynomial.eval_homogenize hdeg (![f a, f b])
      (by simpa using hfb)
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Polynomial.eval_map] using hEval
  constructor
  · intro hzero
    have hmul : p.eval₂ f (f a / f b) * f b ^ p.natDegree = 0 := by
      rw [← he, hzero, map_zero]
    exact (mul_eq_zero.mp hmul).resolve_right (pow_ne_zero _ hfb)
  · intro hroot
    apply IsFractionRing.injective A (FractionRing A)
    rw [he, hroot, zero_mul, map_zero]

private theorem localNormal_filtered_normal
    {J : Type u} [sourceInstance028 : SmallCategory J] [sourceInstance029 : IsFiltered J]
    {F : J ⥤ CommRingCat.{u}} {c : Cocone F} (hc : IsColimit c)
    [hDomain : ∀ i, IsDomain (F.obj i)]
    [hNormal : ∀ i, IsIntegrallyClosed (F.obj i)] :
    IsDomain c.pt ∧ IsIntegrallyClosed c.pt := by
  classical
  let targetDomain : IsDomain c.pt := localNormal_filtered_domain hc
  refine ⟨targetDomain, ?_⟩
  apply (isIntegrallyClosed_iff (R := c.pt) (K := FractionRing c.pt)).mpr
  intro z hz
  obtain ⟨a, b, hbRegular, rfl⟩ := IsFractionRing.div_surjective (A := c.pt) z
  have hb : b ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp hbRegular
  obtain ⟨p, hp, hroot⟩ := hz
  let K := Fin 2 ⊕ {n : ℕ // n ∈ p.support}
  let vals : K → c.pt := Sum.elim (![a, b]) (fun n ↦ p.coeff n.1)
  obtain ⟨j, xj, hxj⟩ := localNormal_finite_representatives hc vals
  let aj : F.obj j := xj (Sum.inl 0)
  let bj : F.obj j := xj (Sum.inl 1)
  let fj : F.obj j →+* c.pt := (c.ι.app j).hom
  have haj : fj aj = a := hxj (Sum.inl 0)
  have hbj : fj bj = b := hxj (Sum.inl 1)
  have hlift : p ∈ Polynomial.lifts fj := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    by_cases hn : n ∈ p.support
    · exact ⟨xj (Sum.inr ⟨n, hn⟩), hxj (Sum.inr ⟨n, hn⟩)⟩
    · refine ⟨0, ?_⟩
      rw [map_zero, (Polynomial.notMem_support_iff.mp hn)]
  obtain ⟨q, hq, hqDegree, hqMonic⟩ :=
    Polynomial.lifts_and_natDegree_eq_and_monic hlift hp
  let w : F.obj j := MvPolynomial.eval (![aj, bj]) (q.homogenize q.natDegree)
  have hw : fj w = fj 0 := by
    rw [map_zero]
    change fj (MvPolynomial.eval (![aj, bj]) (q.homogenize q.natDegree)) = 0
    rw [localNormal_homogeneous_natural, hq, hqDegree, haj, hbj]
    exact (localNormal_clear_denominators p hp a b hb).mpr hroot
  obtain ⟨k, t, htk⟩ := (hc.eq_iff' w 0).mp hw
  let stageDomainAtK : IsDomain (F.obj k) := hDomain k
  let tk : F.obj j →+* F.obj k := (F.map t).hom
  let ak : F.obj k := tk aj
  let bk : F.obj k := tk bj
  let qk : (F.obj k)[X] := q.map tk
  have hbk : bk ≠ 0 := by
    intro hzero
    apply hb
    calc
      b = (c.ι.app j).hom bj := hbj.symm
      _ = (c.ι.app k).hom bk := (localNormal_ringCocone_apply c t bj).symm
      _ = 0 := by rw [hzero, map_zero]
  have hqkMonic : qk.Monic := hqMonic.map tk
  have hqkDegree : qk.natDegree = q.natDegree := hqMonic.natDegree_map tk
  have hhomogeneous :
      MvPolynomial.eval (![ak, bk]) (qk.homogenize qk.natDegree) = 0 := by
    have htk' : tk w = 0 := by simpa only [map_zero] using htk
    change tk (MvPolynomial.eval (![aj, bj]) (q.homogenize q.natDegree)) = 0 at htk'
    rw [localNormal_homogeneous_natural] at htk'
    simpa only [qk, ak, bk, hqkDegree] using htk'
  have hintegral :
      IsIntegral (F.obj k)
        (algebraMap (F.obj k) (FractionRing (F.obj k)) ak /
          algebraMap (F.obj k) (FractionRing (F.obj k)) bk) :=
    ⟨qk, hqkMonic,
      (localNormal_clear_denominators qk hqkMonic ak bk hbk).mp hhomogeneous⟩
  obtain ⟨yk, hyk⟩ :=
    (isIntegrallyClosed_iff (R := F.obj k) (K := FractionRing (F.obj k))).mp
      (hNormal k) hintegral
  have hfbk : algebraMap (F.obj k) (FractionRing (F.obj k)) bk ≠ 0 := by
    intro he
    apply hbk
    exact (IsFractionRing.injective (F.obj k) (FractionRing (F.obj k)))
      (he.trans (map_zero _).symm)
  have hak : ak = yk * bk := by
    apply IsFractionRing.injective (F.obj k) (FractionRing (F.obj k))
    rw [map_mul]
    exact ((eq_div_iff hfbk).mp hyk).symm
  let y : c.pt := (c.ι.app k).hom yk
  have hab : a = y * b := by
    have h1 : (c.ι.app k).hom ak = a := (localNormal_ringCocone_apply c t aj).trans haj
    have h2 : (c.ι.app k).hom bk = b := (localNormal_ringCocone_apply c t bj).trans hbj
    rw [← h1, ← h2, hak, map_mul]
  refine ⟨y, ?_⟩
  apply (eq_div_iff (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hbRegular)).mpr
  rw [← map_mul, ← hab]

private theorem localNormal_localizedEtale_source_port
    (R : Type u) [sourceInstance030 : CommRing R] [sourceInstance031 : IsDomain R] [sourceInstance032 : IsIntegrallyClosed R]
    (A : Type u) [sourceInstance033 : CommRing A] [sourceInstance034 : Algebra R A] [sourceInstance035 : Algebra.Etale R A]
    (q : Ideal A) [sourceInstance036 : q.IsPrime]
    (A_q : Type u) [sourceInstance037 : CommRing A_q] [sourceInstance038 : Algebra A A_q] [sourceInstance039 : IsLocalization.AtPrime A_q q] :
    IsDomain A_q ∧ IsIntegrallyClosed A_q := by
  exact Algebra.Etale.isDomain_and_isIntegrallyClosed_of_isLocalization_atPrime R A q A_q

private theorem henselization_localization_normal
    (R : Type u) [instR : CommRing R] [instLocal : IsLocalRing R] [instDomain : IsDomain R] [instNormal : IsIntegrallyClosed R] :
    IsDomain (Localization.AtPrime (maximalIdeal (pairHenselization (maximalIdeal R)))) ∧
      IsIntegrallyClosed
        (Localization.AtPrime (maximalIdeal (pairHenselization (maximalIdeal R)))) := by
  let I : Ideal R := maximalIdeal R
  let H := pairHenselization I
  let m : Ideal H := maximalIdeal H
  have hmPrime : m.IsPrime := Ideal.IsMaximal.isPrime (IsLocalRing.maximalIdeal.isMaximal _)
  let P : ColimitPresentation (PairNbhd I) (CommAlgCat.of R H) :=
    ColimitPresentation.colimit (pairAlg I)
  let F : PairNbhd I ⥤ CommRingCat.{u} :=
    LocalNormalLocalization.localizationDiag P m
  have stageNormal (j : PairNbhd I) :
      IsDomain (F.obj j) ∧ IsIntegrallyClosed (F.obj j) := by
    change IsDomain (Localization.AtPrime (LocalNormalLocalization.contractionIdeal P m j)) ∧
      IsIntegrallyClosed (Localization.AtPrime (LocalNormalLocalization.contractionIdeal P m j))
    exact @localNormal_localizedEtale_source_port R instR instDomain instNormal
      (P.diag.obj j) _ (P.diag.obj j).algebra
      (algebraicHenselizationDiagram_etale _ j)
      (LocalNormalLocalization.contractionIdeal P m j)
      (LocalNormalLocalization.contractionIdeal_isPrime P m j)
      (Localization.AtPrime (LocalNormalLocalization.contractionIdeal P m j)) _ _ _
  let stageDomain : ∀ j, IsDomain (F.obj j) := fun j ↦ (stageNormal j).1
  let stageIntegrallyClosed : ∀ j, IsIntegrallyClosed (F.obj j) := fun j ↦ (stageNormal j).2
  exact localNormal_filtered_normal
    (LocalNormalLocalization.isColimitLocalizationCocone P m)

/-- The henselization of a normal local domain is a normal domain -/
theorem _root_.solution
    (R : Type u) [instR : CommRing R] [instLocal : IsLocalRing R] [instDomain : IsDomain R] [instNormal : IsIntegrallyClosed R] :
    IsDomain (pairHenselization (maximalIdeal R)) ∧
      IsIntegrallyClosed (pairHenselization (maximalIdeal R)) := by
  let H := pairHenselization (maximalIdeal R)
  let m := maximalIdeal H
  have hm : m.primeCompl ≤ IsUnit.submonoid H := by
    intro x hx
    exact IsLocalRing.notMem_maximalIdeal.mp (Ideal.mem_primeCompl_iff.mp hx)
  let e : H ≃ₐ[H] Localization.AtPrime m := IsLocalization.atUnits H m.primeCompl hm
  obtain ⟨hd, hn⟩ := henselization_localization_normal R
  let domainLocalization : IsDomain (Localization.AtPrime m) := hd
  let normalLocalization : IsIntegrallyClosed (Localization.AtPrime m) := hn
  constructor
  · exact e.toRingEquiv.toMulEquiv.isDomain (Localization.AtPrime m)
  · exact IsIntegrallyClosed.of_equiv e.symm.toRingEquiv

end WeilConjectures.Etale
end

end
