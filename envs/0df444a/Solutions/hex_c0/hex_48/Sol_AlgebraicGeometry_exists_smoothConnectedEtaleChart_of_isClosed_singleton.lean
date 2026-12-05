-- Prove2me | solution 1 for AlgebraicGeometry.exists_smoothConnectedEtaleChart_of_isClosed_singleton
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T23:09:34.6533+00:00
-- url     : https://prove2.me/submissions/fd4e48b0-98b9-41ef-b20a-8222f728c9fc

import Mathlib
import Definitions.hex_e4.hex_70.Def_AlgebraicGeometry_SmoothConnectedEtaleChart_SmoothEtaleChartsWithConnectedFibers
import Theorems.hex_a2.hex_2d.Thm_AlgebraicGeometry_Smooth_exists_etale_coordinates
import Theorems.hex_51.hex_a9.Thm_AlgebraicGeometry_geometricallyConnected_resLE_of_subset_connectedComponentIn
import Theorems.hex_4f.hex_7d.Thm_AlgebraicGeometry_isOpen_connectedComponentIn_fibre_of_smooth
import Theorems.hex_22.hex_7b.Thm_RingHom_Etale_quotient_span_sub_of_etale_eval2Hom

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.exists_smoothConnectedEtaleChart_of_isClosed_singleton`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- Étale charts with geometrically connected fibres through a closed point -/
theorem _root_.solution
    {K : Type} [Field K] [IsAlgClosed K] {X S : Scheme.{0}} (π : S ⟶ Spec (.of K))
    [LocallyOfFiniteType π] (f : X ⟶ S) [Smooth f] (x : X) (hx : IsClosed ({x} : Set X)) :
    ∃ (C : SmoothConnectedEtaleChart f) (y : C.U), C.toX y = x := by
  classical
  obtain ⟨S₀, hS₀, W, hW, hxW, e, d, t, ht⟩ := AlgebraicGeometry.Smooth.exists_etale_coordinates f x
  let φ : Γ(S, S₀) →+* Γ(X, W) := (f.appLE S₀ W e).hom
  let κA : K →+* Γ(S, S₀) := (π.appLE ⊤ S₀ le_top).hom.comp (Scheme.ΓSpecIso (.of K)).inv.hom
  let _ : Algebra K Γ(X, W) := (φ.comp κA).toAlgebra
  have hftπ : (π.appLE ⊤ S₀ le_top).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType π inferInstance ⟨⊤, isAffineOpen_top _⟩ ⟨S₀, hS₀⟩ le_top
  have hftf : (f.appLE S₀ W e).hom.FiniteType :=
    HasRingHomProperty.appLE @LocallyOfFiniteType f inferInstance ⟨S₀, hS₀⟩ ⟨W, hW⟩ e
  have hftiso : (Scheme.ΓSpecIso (.of K)).inv.hom.FiniteType :=
    RingHom.FiniteType.of_surjective _ (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of K)).inv).2
  have : Algebra.FiniteType K Γ(X, W) := hftf.comp (hftπ.comp hftiso)

  obtain ⟨𝔪, h𝔪⟩ : x ∈ Set.range hW.fromSpec := by rw [hW.range_fromSpec]; exact hxW
  have hset : hW.fromSpec ⁻¹' {x} = {𝔪} := by
    ext q
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    rw [← h𝔪]
    exact hW.fromSpec.isOpenEmbedding.injective.eq_iff
  have hmax : 𝔪.asIdeal.IsMaximal := by
    have h := hx.preimage hW.fromSpec.continuous
    rw [hset] at h
    exact (PrimeSpectrum.isClosed_singleton_iff_isMaximal 𝔪).mp h
  let _ : Field (Γ(X, W) ⧸ 𝔪.asIdeal) := Ideal.Quotient.field _
  have : Algebra.FiniteType K (Γ(X, W) ⧸ 𝔪.asIdeal) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K 𝔪.asIdeal)
      Ideal.Quotient.mk_surjective
  have : Module.Finite K (Γ(X, W) ⧸ 𝔪.asIdeal) := finite_of_finite_type_of_isJacobsonRing K _
  have hbij : Function.Bijective (algebraMap K (Γ(X, W) ⧸ 𝔪.asIdeal)) :=
    IsAlgClosed.algebraMap_bijective_of_isIntegral
  have ha : ∀ i, ∃ c : K, t i - algebraMap K Γ(X, W) c ∈ 𝔪.asIdeal := by
    intro i
    obtain ⟨c, hc⟩ := hbij.2 (Ideal.Quotient.mk _ (t i))
    refine ⟨c, Ideal.Quotient.eq.mp ?_⟩
    rw [← hc]
    rfl
  choose c hc using ha
  let a : Fin d → Γ(S, S₀) := fun i => κA (c i)
  let I := Ideal.span (Set.range fun i => t i - φ (a i))
  have hI𝔪 : I ≤ 𝔪.asIdeal := Ideal.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact hc i)
  have hét := RingHom.Etale.quotient_span_sub_of_etale_eval2Hom φ t ht a
  have : Algebra.FiniteType K (Γ(X, W) ⧸ I) :=
    Algebra.FiniteType.of_surjective (Ideal.Quotient.mkₐ K I) Ideal.Quotient.mk_surjective
  have : IsNoetherianRing (Γ(X, W) ⧸ I) := Algebra.FiniteType.isNoetherianRing K _

  let mkI : Γ(X, W) ⟶ CommRingCat.of (Γ(X, W) ⧸ I) := CommRingCat.ofHom (Ideal.Quotient.mk I)
  let ζ' : Spec (.of (Γ(X, W) ⧸ I)) ⟶ S₀.toScheme :=
    Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp φ)) ≫ hS₀.isoSpec.inv
  have : Etale (Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk I).comp φ))) := by
    rw [HasRingHomProperty.Spec_iff (P := @Etale)]
    exact hét
  have : Etale ζ' := by dsimp only [ζ']; infer_instance
  let fW : W.toScheme ⟶ S₀.toScheme := f.resLE S₀ W e
  let ω : Spec (.of (Γ(X, W) ⧸ I)) ⟶ W.toScheme := Spec.map mkI ≫ hW.isoSpec.inv
  have hiso : hW.isoSpec.inv ≫ fW = Spec.map (f.appLE S₀ W e) ≫ hS₀.isoSpec.inv := by
    rw [← cancel_mono S₀.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, ← Category.assoc,
      IsAffineOpen.isoSpec_inv_ι, Category.assoc, IsAffineOpen.isoSpec_inv_ι,
      IsAffineOpen.SpecMap_appLE_fromSpec]
  have hω : ω ≫ fW = ζ' := by
    simp only [ω, ζ', Category.assoc]
    rw [hiso, ← Category.assoc, ← Spec.map_comp]
    rfl

  let p := pullback.snd fW ζ'
  let σ : Spec (.of (Γ(X, W) ⧸ I)) ⟶ pullback fW ζ' := pullback.lift ω (𝟙 _) (by rw [hω, Category.id_comp])
  have hσ : σ ≫ p = 𝟙 _ := pullback.lift_snd _ _ _
  have : IsAffine W.toScheme := hW
  have : IsAffine S₀.toScheme := hS₀
  have : IsAffine (pullback fW ζ') := inferInstance
  have : IsLocallyNoetherian (pullback fW ζ') := LocallyOfFiniteType.isLocallyNoetherian p
  have : IsNoetherian (pullback fW ζ') := {}
  have hX0 := AlgebraicGeometry.isOpen_connectedComponentIn_fibre_of_smooth p σ hσ
  have hfσ : ∀ w, p (σ w) = w := fun w => by rw [← Scheme.Hom.comp_apply, hσ]; rfl

  obtain ⟨z₀, hz⟩ : 𝔪 ∈ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) := by
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    exact hI𝔪
  let z : Spec (CommRingCat.of (Γ(X, W) ⧸ I)) := z₀
  have hσz0 : σ z ∈ {y | y ∈ connectedComponentIn (p ⁻¹' {p y}) (σ (p y))} := by
    show σ z ∈ connectedComponentIn (p ⁻¹' {p (σ z)}) (σ (p (σ z)))
    rw [hfσ]
    exact mem_connectedComponentIn (hfσ z)
  obtain ⟨_, ⟨_, ⟨r, rfl⟩, rfl⟩, hσzr, hrsub⟩ :=
    (isBasis_basicOpen (pullback fW ζ')).exists_subset_of_mem_open hσz0 hX0
  have hzr : z ∈ σ ⁻¹' ((pullback fW ζ').basicOpen r : Set _) := hσzr
  obtain ⟨_, ⟨_, ⟨h, rfl⟩, rfl⟩, hzh, hhsub⟩ :=
    (isBasis_basicOpen (Spec (.of (Γ(X, W) ⧸ I)))).exists_subset_of_mem_open hzr
      (((pullback fW ζ').basicOpen r).isOpen.preimage σ.continuous)
  let V := (Spec (.of (Γ(X, W) ⧸ I))).basicOpen h
  let U' := (pullback fW ζ').basicOpen (r * p.appTop h)
  have hU'eq : (U' : Set _) = ((pullback fW ζ').basicOpen r : Set _) ∩ p ⁻¹' (V : Set _) := by
    rw [show U' = _ from Scheme.basicOpen_mul _ r (p.appTop h), ← Scheme.preimage_basicOpen_top]
    rfl
  have hU'aff : IsAffineOpen U' := (isAffineOpen_top _).basicOpen _
  have hVaff : IsAffineOpen V := (isAffineOpen_top _).basicOpen _
  have hmem : ∀ w, w ∈ U' → w ∈ ((pullback fW ζ').basicOpen r : Set _) ∩ p ⁻¹' (V : Set _) := by
    intro w hw
    have : w ∈ (U' : Set _) := hw
    rwa [hU'eq] at this
  have hU'V : U' ≤ p ⁻¹ᵁ V := fun w hw => (hmem w hw).2
  have hU'0 : ∀ w ∈ U', w ∈ connectedComponentIn (p ⁻¹' {p w}) (σ (p w)) :=
    fun w hw => hrsub (hmem w hw).1
  have hσU' : ∀ w ∈ V, σ w ∈ U' := by
    intro w hw
    show σ w ∈ (U' : Set _)
    rw [hU'eq]
    refine ⟨hhsub hw, ?_⟩
    show p (σ w) ∈ (V : Set _)
    rw [hfσ]
    exact hw
  have hVU' : V ≤ σ ⁻¹ᵁ U' := fun w hw => hσU' w hw
  have : IsAffine U'.toScheme := hU'aff
  have : IsAffine V.toScheme := hVaff
  let C : SmoothConnectedEtaleChart f :=
    { U := U'.toScheme
      V := V.toScheme
      toX := U'.ι ≫ pullback.fst fW ζ' ≫ W.ι
      toV := p.resLE V U' hU'V
      toS := V.ι ≫ ζ' ≫ S₀.ι
      «section» := σ.resLE U' V hVU'
      etale_toX := inferInstance
      etale_toS := inferInstance
      affine_U := inferInstance
      affine_V := inferInstance
      smooth_toV := inferInstance
      connected_fibers := AlgebraicGeometry.geometricallyConnected_resLE_of_subset_connectedComponentIn
        p σ hσ hX0 V U' hU'V hU'0 hσU'
      commutes := by
        simp only [Category.assoc]
        rw [← Scheme.Hom.resLE_comp_ι f e, pullback.condition_assoc, Scheme.Hom.resLE_comp_ι_assoc]
      section_comp := by
        rw [← cancel_mono V.ι, Category.assoc, Scheme.Hom.resLE_comp_ι, Scheme.Hom.resLE_comp_ι_assoc,
          hσ, Category.comp_id, Category.id_comp] }
  refine ⟨C, ⟨σ z, hσU' z hzh⟩, ?_⟩
  show W.ι (pullback.fst fW ζ' (σ z)) = x
  have h1 : pullback.fst fW ζ' (σ z) = ω z := by rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
  rw [h1, ← Scheme.Hom.comp_apply]
  show (Spec.map mkI ≫ hW.isoSpec.inv ≫ W.ι) z = x
  rw [IsAffineOpen.isoSpec_inv_ι]
  show hW.fromSpec (PrimeSpectrum.comap (Ideal.Quotient.mk I) z₀) = x
  rw [hz, h𝔪]

end
