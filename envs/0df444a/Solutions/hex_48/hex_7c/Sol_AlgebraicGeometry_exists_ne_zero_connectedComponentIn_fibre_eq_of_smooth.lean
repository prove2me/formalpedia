-- Prove2me | solution 1 for AlgebraicGeometry.exists_ne_zero_connectedComponentIn_fibre_eq_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:56:38.153162+00:00
-- url     : https://prove2.me/submissions/0e7ba8a3-bdea-4ad5-9327-85d298d00ce1

import Mathlib
import Theorems.hex_1b.hex_f7.Thm_AlgebraicGeometry_exists_ne_zero_forall_isPreconnected_fibre_of_smooth
import Theorems.hex_9c.hex_24.Thm_AlgebraicGeometry_irreducibleSpace_pullback_algebraicClosure_of_smooth_of_isPreconnected
import Theorems.hex_97.hex_14.Thm_TopologicalSpace_NoetherianSpace_mem_nhds_of_isConstructible_of_forall_isIrreducible
import Theorems.hex_47.hex_2a.Thm_GlobalTheory_ConnOpen_isOpen_connectedComponent_noetherian

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.exists_ne_zero_connectedComponentIn_fibre_eq_of_smooth`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- $X^0$ is open and closed over a dense open of an integral affine base -/
theorem _root_.solution
    {R : Type} [CommRing R] [IsDomain R] [IsNoetherianRing R] {X : Scheme.{0}}
    (f : X ⟶ Spec (.of R)) [Smooth f] [QuasiCompact f] (σ : Spec (.of R) ⟶ X) (hσ : σ ≫ f = 𝟙 _) :
    ∃ a : R, a ≠ 0 ∧ ∃ O : Set X, IsOpen O ∧ ∃ C : Set X, IsClosed C ∧
      ∀ x : X, a ∉ (f x).asIdeal →
        (x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x)) ↔ x ∈ O) ∧
          (x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x)) ↔ x ∈ C) := by
  classical
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace f
  have : IsNoetherian X := {}
  have hfσ : ∀ p, f (σ p) = p := fun p => by rw [← Scheme.Hom.comp_apply, hσ]; rfl
  let η : Spec (.of R) := ⟨⊥, Ideal.isPrime_bot⟩
  have hηgen : ∀ q : Spec (.of R), η ⤳ q := fun q =>
    (PrimeSpectrum.le_iff_specializes η q).mp bot_le
  let F := f ⁻¹' {η}
  have hσF : σ η ∈ F := hfσ η
  let X0 := connectedComponentIn F (σ η)

  obtain ⟨O₁, hO₁, hO₁F⟩ : ∃ O₁ : Set X, IsOpen O₁ ∧ O₁ ∩ F = X0 := by
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp
      (GlobalTheory.ConnOpen.isOpen_connectedComponent_noetherian (⟨_, hσF⟩ : F))
    refine ⟨O, hO, ?_⟩
    show O ∩ F = connectedComponentIn F (σ η)
    rw [connectedComponentIn_eq_image hσF, ← hOeq]
    ext z
    constructor
    · rintro ⟨hzO, hzF⟩
      exact ⟨⟨z, hzF⟩, hzO, rfl⟩
    · rintro ⟨⟨z, hz⟩, hzO, rfl⟩
      exact ⟨hzO, hz⟩
  obtain ⟨C₁, hC₁, hC₁F⟩ : ∃ C₁ : Set X, IsClosed C₁ ∧ C₁ ∩ F = X0 := by
    obtain ⟨C, hC, hCeq⟩ := isClosed_induced_iff.mp
      (isClosed_connectedComponent (x := (⟨_, hσF⟩ : F)))
    refine ⟨C, hC, ?_⟩
    show C ∩ F = connectedComponentIn F (σ η)
    rw [connectedComponentIn_eq_image hσF, ← hCeq]
    ext z
    constructor
    · rintro ⟨hzC, hzF⟩
      exact ⟨⟨z, hzF⟩, hzC, rfl⟩
    · rintro ⟨⟨z, hz⟩, hzC, rfl⟩
      exact ⟨hzC, hz⟩
  have hX0F : X0 ⊆ F := connectedComponentIn_subset _ _
  let X00 := closure X0
  let T := closure (F ∩ O₁ᶜ)
  have hX00F : X00 ∩ F = X0 := by
    apply subset_antisymm
    · rintro z ⟨hz, hzF⟩
      rw [← hC₁F]
      exact ⟨hC₁.closure_subset_iff.mpr (hC₁F ▸ Set.inter_subset_left) hz, hzF⟩
    · intro z hz
      exact ⟨subset_closure hz, hX0F hz⟩
  have hTF : T ∩ F = F ∩ O₁ᶜ := by
    apply subset_antisymm
    · rintro z ⟨hz, hzF⟩
      exact ⟨hzF, hO₁.isClosed_compl.closure_subset_iff.mpr Set.inter_subset_right hz⟩
    · rintro z ⟨hzF, hzO⟩
      exact ⟨subset_closure ⟨hzF, hzO⟩, hzF⟩

  let B₁ : Set X := (X00 ∩ T) ∪ (X00 ∪ T)ᶜ
  have hB₁c : Topology.IsConstructible B₁ := by
    have hcl : ∀ Z : Set X, IsClosed Z → Topology.IsConstructible Z := fun Z hZ => by
      have h := (TopologicalSpace.NoetherianSpace.isCompact Zᶜ).isConstructible hZ.isOpen_compl
      simpa using h.compl
    exact (hcl _ (isClosed_closure.inter isClosed_closure)).union
      ((hcl _ (isClosed_closure.union isClosed_closure)).compl)
  have hB₁F : ∀ z ∈ B₁, f z ≠ η := by
    rintro z (⟨h1, h2⟩ | h) hz
    · have a : z ∈ X0 := hX00F ▸ ⟨h1, hz⟩
      have b : z ∈ F ∩ O₁ᶜ := hTF ▸ ⟨h2, hz⟩
      exact b.2 ((hO₁F ▸ a : z ∈ O₁ ∩ F).1)
    · apply h
      by_cases hzO : z ∈ O₁
      · exact Or.inl (subset_closure (hO₁F ▸ ⟨hzO, hz⟩ : z ∈ X0))
      · exact Or.inr (subset_closure ⟨hz, hzO⟩)
  let E : Set (Spec (.of R)) := (f '' B₁)ᶜ
  have hEc : Topology.IsConstructible E := (f.isConstructible_image hB₁c).compl
  have hηE : η ∈ E := by
    rintro ⟨z, hz, hzη⟩
    exact hB₁F z hz hzη
  have hEn : E ∈ nhds η := by
    refine TopologicalSpace.NoetherianSpace.mem_nhds_of_isConstructible_of_forall_isIrreducible hEc η ?_
    intro Tt _ hTc hηT
    have hT : Tt = Set.univ := Set.eq_univ_of_forall fun q => (hηgen q).mem_closed hTc hηT
    subst hT
    rw [Set.inter_univ]
    intro q _
    exact closure_mono (Set.singleton_subset_iff.mpr hηE) (specializes_iff_mem_closure.mp (hηgen q))
  obtain ⟨_, ⟨_, ⟨a₁, rfl⟩, rfl⟩, hηa₁, ha₁E⟩ := PrimeSpectrum.isBasis_basic_opens.mem_nhds_iff.mp hEn
  have ha₁ : a₁ ≠ 0 := fun h => hηa₁ (by rw [h]; exact zero_mem _)

  let U0 : X.Opens := ⟨Tᶜ, isClosed_closure.isOpen_compl⟩
  have hσηU : σ η ∈ (U0 : Set X) := by
    intro hT
    have b : σ η ∈ F ∩ O₁ᶜ := hTF ▸ ⟨hT, hσF⟩
    exact b.2 ((hO₁F ▸ (mem_connectedComponentIn hσF) : σ η ∈ O₁ ∩ F).1)
  have : CompactSpace U0 :=
    isCompact_iff_compactSpace.mp (TopologicalSpace.NoetherianSpace.isCompact (U0 : Set X))
  have : IsNoetherian U0 := {}
  have hqc : QuasiCompact (U0.ι ≫ f) := by
    set_option backward.isDefEq.respectTransparency.types false in
    exact (HasAffineProperty.iff_of_isAffine (P := @QuasiCompact)).mpr inferInstance
  have hrange : Set.range ((Spec (.of R)).fromSpecResidueField η ≫ σ) ⊆ Set.range U0.ι := by
    rintro _ ⟨w, rfl⟩
    rw [Scheme.Opens.range_ι]
    have : ((Spec (.of R)).fromSpecResidueField η) w = η := Scheme.fromSpecResidueField_apply _ _
    rw [Scheme.Hom.comp_apply, this]
    exact hσηU
  let e₀ := IsOpenImmersion.lift U0.ι ((Spec (.of R)).fromSpecResidueField η ≫ σ) hrange
  have he₀ : e₀ ≫ (U0.ι ≫ f) = (Spec (.of R)).fromSpecResidueField η := by
    rw [← Category.assoc, IsOpenImmersion.lift_fac, Category.assoc, hσ, Category.comp_id]
  have himgF : U0.ι '' ((U0.ι ≫ f) ⁻¹' {η}) = X0 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hwF : U0.ι w ∈ F := hw
      by_contra hn
      have hT : U0.ι w ∈ F ∩ O₁ᶜ := ⟨hwF, fun hO => hn (hO₁F ▸ ⟨hO, hwF⟩)⟩
      exact w.2 (subset_closure hT)
    · intro hz
      have hzU : z ∈ (U0 : Set X) := by
        intro hT
        have b : z ∈ F ∩ O₁ᶜ := hTF ▸ ⟨hT, hX0F hz⟩
        exact b.2 ((hO₁F ▸ hz : z ∈ O₁ ∩ F).1)
      exact ⟨⟨z, hzU⟩, hX0F hz, rfl⟩
  have hconn : _root_.IsPreconnected ((U0.ι ≫ f) ⁻¹' {η}) := by
    rw [← U0.ι.isOpenEmbedding.toIsInducing.isPreconnected_image, himgF]
    exact isPreconnected_connectedComponentIn
  have hirr := AlgebraicGeometry.irreducibleSpace_pullback_algebraicClosure_of_smooth_of_isPreconnected
    (U0.ι ≫ f) e₀ he₀ hconn
  obtain ⟨a₂, ha₂, hfib⟩ := AlgebraicGeometry.exists_ne_zero_forall_isPreconnected_fibre_of_smooth
    (U0.ι ≫ f) hirr
  have hσU : IsOpen (σ ⁻¹' (U0 : Set X)) := U0.isOpen.preimage σ.continuous
  obtain ⟨_, ⟨_, ⟨a₃, rfl⟩, rfl⟩, hηa₃, ha₃U⟩ :=
    PrimeSpectrum.isBasis_basic_opens.mem_nhds_iff.mp (hσU.mem_nhds hσηU)
  have ha₃ : a₃ ≠ 0 := fun h => hηa₃ (by rw [h]; exact zero_mem _)
  refine ⟨a₁ * a₂ * a₃, mul_ne_zero (mul_ne_zero ha₁ ha₂) ha₃, Tᶜ, isClosed_closure.isOpen_compl,
    X00, isClosed_closure, fun x hx => ?_⟩
  set p := f x with hp
  have hp₁ : a₁ ∉ p.asIdeal := fun h => hx (p.asIdeal.mul_mem_right _ (p.asIdeal.mul_mem_right _ h))
  have hp₂ : a₂ ∉ p.asIdeal := fun h => hx (p.asIdeal.mul_mem_right _ (p.asIdeal.mul_mem_left _ h))
  have hp₃ : a₃ ∉ p.asIdeal := fun h => hx (p.asIdeal.mul_mem_left _ h)
  have hgood : ∀ z, f z = p → z ∉ B₁ := fun z hz hzB => ha₁E hp₁ ⟨z, hzB, hz⟩
  have hσp : σ p ∈ Tᶜ := ha₃U hp₃
  have hσpX00 : σ p ∈ X00 := by
    have := hgood (σ p) (hfσ p)
    by_contra h
    exact this (Or.inr (by rintro (h' | h'); exacts [h h', hσp h']))
  have hfpF : σ p ∈ f ⁻¹' {p} := hfσ p

  have hGconn : _root_.IsPreconnected (Tᶜ ∩ f ⁻¹' {p}) := by
    have : U0.ι '' ((U0.ι ≫ f) ⁻¹' {p}) = Tᶜ ∩ f ⁻¹' {p} := by
      ext z
      constructor
      · rintro ⟨w, hw, rfl⟩
        exact ⟨w.2, hw⟩
      · rintro ⟨hzT, hzp⟩
        exact ⟨⟨z, hzT⟩, hzp, rfl⟩
    rw [← this]
    exact (hfib p hp₂).image _ U0.ι.continuous.continuousOn
  have hcomp : connectedComponentIn (f ⁻¹' {p}) (σ p) = Tᶜ ∩ f ⁻¹' {p} := by
    apply subset_antisymm
    · intro z hz
      have hS := (isPreconnected_connectedComponentIn (F := f ⁻¹' {p}) (x := σ p))
      have h1 : connectedComponentIn (f ⁻¹' {p}) (σ p) ⊆ Tᶜ ∪ X00ᶜ := by
        intro w hw
        have hw' : f w = p := (connectedComponentIn_subset _ _ hw : w ∈ f ⁻¹' {p})
        by_contra hn
        simp only [Set.mem_union, Set.mem_compl_iff, not_or, not_not] at hn
        exact hgood w hw' (Or.inl ⟨hn.2, hn.1⟩)
      have h2 : connectedComponentIn (f ⁻¹' {p}) (σ p) ∩ (Tᶜ ∩ X00ᶜ) = ∅ := by
        refine Set.eq_empty_iff_forall_notMem.mpr ?_
        rintro w ⟨hw, hwT, hwX⟩
        have hw' : f w = p := (connectedComponentIn_subset _ _ hw : w ∈ f ⁻¹' {p})
        exact hgood w hw' (Or.inr (by rintro (h' | h'); exacts [hwX h', hwT h']))
      rcases isPreconnected_iff_subset_of_disjoint.mp hS Tᶜ X00ᶜ isClosed_closure.isOpen_compl
          isClosed_closure.isOpen_compl h1 h2 with h | h
      · exact ⟨h hz, connectedComponentIn_subset _ _ hz⟩
      · exact absurd hσpX00 (h (mem_connectedComponentIn hfpF))
    · exact hGconn.subset_connectedComponentIn ⟨hσp, hfpF⟩ Set.inter_subset_right
  have hxp : x ∈ f ⁻¹' {p} := rfl
  rw [hcomp]
  have hiff : x ∈ Tᶜ ↔ x ∈ X00 := by
    constructor
    · intro hxT
      by_contra hn
      exact hgood x rfl (Or.inr (by rintro (h' | h'); exacts [hn h', hxT h']))
    · intro hxX hxT
      exact hgood x rfl (Or.inl ⟨hxX, hxT⟩)
  exact ⟨⟨fun h => h.1, fun h => ⟨h, hxp⟩⟩, ⟨fun h => hiff.mp h.1, fun h => ⟨hiff.mpr h, hxp⟩⟩⟩

end
