-- Prove2me | solution 1 for WeilConjectures.Etale.exists_splitCover_nbhd
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T07:26:51.676684+00:00
-- url     : https://prove2.me/submissions/2123c48c-8390-4443-b690-9500ae6af4cf

import Mathlib
import Definitions.hex_1f.hex_16.Def_WeilConjectures_Etale_FiniteEtaleSplitting
import Theorems.hex_e3.hex_72.Thm_WeilConjectures_Etale_exists_etale_split_finiteEtale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_splitCover_nbhd`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TensorProduct FiniteFields.Etale

namespace WeilConjectures.Etale

universe u

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}}

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 3200000 in

/-- A finite étale morphism splits over an étale neighbourhood of every point -/
theorem _root_.solution (π : Y ⟶ X) [Etale π] [IsFinite π] (x : X) :
    ∃ (V : Scheme.{u}) (g : V ⟶ X) (_ : Etale g), x ∈ Set.range g ∧
      Nonempty (SplitCover (pullback.snd π g)) := by

  obtain ⟨A, ιA, _, ⟨a₀, ha₀⟩, -⟩ := Scheme.exists_affine_mem_range_and_range_subset
    (x := x) (U := ⊤) trivial
  obtain ⟨B, ψ, eY, hψfin, heY⟩ := exists_spec_model π ιA
  let _ : Algebra A B := ψ.hom.toAlgebra
  have : Module.Finite A B := hψfin
  have hψSpec : Spec.map ψ = eY.inv ≫ pullback.fst ιA π := by
    rw [← heY, Iso.inv_hom_id_assoc]
  have : Etale (Spec.map ψ) := by rw [hψSpec]; infer_instance
  have hψet : ψ.hom.Etale := by
    rw [← HasRingHomProperty.Spec_iff (P := @Etale)]; infer_instance
  have : Algebra.Etale A B := hψet

  let p₀ := a₀.asIdeal
  let Ω := AlgebraicClosure p₀.ResidueField
  let _ : Algebra A Ω := ((algebraMap p₀.ResidueField Ω).comp (algebraMap A _)).toAlgebra
  have hker : RingHom.ker (algebraMap A Ω) = p₀ := by
    ext a
    change (algebraMap p₀.ResidueField Ω) (algebraMap A _ a) = 0 ↔ _
    rw [map_eq_zero_iff _ (algebraMap p₀.ResidueField Ω).injective,
      Ideal.algebraMap_residueField_eq_zero]
  obtain ⟨R, _, _, _, φ, n, E, τ, horth, hsum, hidem, hτ⟩ :=
    exists_etale_split_finiteEtale (A := A) (B := B) (Ω := Ω)

  let πR : Spec (.of R) ⟶ Spec A := Spec.map (CommRingCat.ofHom (algebraMap A R))
  have : Etale πR := HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.2 inferInstance)
  let g : Spec (.of R) ⟶ X := πR ≫ ιA
  let v : Spec (.of R) := ⟨RingHom.ker φ.toRingHom, RingHom.ker_isPrime _⟩
  have hv : πR v = a₀ := by
    apply PrimeSpectrum.ext
    change (RingHom.ker φ.toRingHom).comap (algebraMap A R) = p₀
    ext a
    rw [Ideal.mem_comap, RingHom.mem_ker]
    change φ (algebraMap A R a) = 0 ↔ a ∈ p₀
    rw [φ.commutes, ← RingHom.mem_ker, hker]

  let iL : Spec (.of (R ⊗[A] B)) ⟶ Spec (.of R) := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeLeftRingHom : R →+* R ⊗[A] B))
  let iR : Spec (.of (R ⊗[A] B)) ⟶ Spec B := Spec.map (CommRingCat.ofHom
    (Algebra.TensorProduct.includeRight.toRingHom : (B : Type u) →+* R ⊗[A] B))
  have sq₁ := isPullback_tensor A R B
  have sq₂ : IsPullback iL (iR ≫ eY.inv) πR (pullback.fst ιA π) := by
    refine (sq₁.of_iso (Iso.refl _) eY.symm (Iso.refl _) (Iso.refl _) ?_ ?_ ?_ ?_).flip
    · simp [iR]
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
    · simp only [Iso.symm_hom, Iso.refl_hom, Category.comp_id]
      exact hψSpec
    · simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl
  have sq := (sq₂.paste_vert (IsPullback.of_hasPullback ιA π)).flip
  let eV : Spec (.of (R ⊗[A] B)) ≅ pullback π g := sq.isoPullback
  have heVsnd : eV.hom ≫ pullback.snd π g = iL := sq.isoPullback_hom_snd

  let sp : Fin n → (Spec (.of R) ⟶ Spec (.of (R ⊗[A] B))) := fun k ↦
    Spec.map (CommRingCat.ofHom (τ k).toRingHom)
  have hsp : ∀ k, IsOpenImmersion (sp k) := fun k ↦
    isOpenImmersion_spec_retraction (τ k) (E k) (hidem k) (hτ k)
  have hsprange : ∀ k (p : Spec (.of (R ⊗[A] B))), p ∈ Set.range (sp k) ↔ E k ∉ p.asIdeal :=
    fun k p ↦ mem_range_comap_retraction_iff (τ k) (E k) (hidem k) (hτ k) p
  refine ⟨Spec (.of R), g, inferInstance, ⟨v, by change ιA (πR v) = x; rw [hv, ha₀]⟩, ⟨{
    n := n
    σ := fun k ↦ sp k ≫ eV.hom
    σ_π := fun k ↦ ?_
    isOpenImmersion := fun k ↦ by have := hsp k; infer_instance
    cover := fun y ↦ ?_
    disjoint := fun k l hkl ↦ ?_ }⟩⟩
  · rw [Category.assoc, heVsnd]
    change Spec.map _ ≫ Spec.map _ = 𝟙 _
    rw [← Spec.map_comp, ← Spec.map_id]
    congr 1
    ext r
    exact (τ k).commutes r
  ·
    have hne : ∃ k, E k ∉ (eV.inv y).asIdeal := by
      by_contra h
      push Not at h
      apply (eV.inv y).isPrime.ne_top
      rw [Ideal.eq_top_iff_one, ← hsum]
      exact Ideal.sum_mem _ (fun k _ ↦ h k)
    obtain ⟨k, hk⟩ := hne
    obtain ⟨w, hw⟩ := (hsprange k _).2 hk
    refine ⟨k, w, ?_⟩
    change eV.hom (sp k w) = y
    rw [hw, ← Scheme.Hom.comp_apply, Iso.inv_hom_id]
    rfl
  · rw [Set.disjoint_left]
    rintro z ⟨w₁, rfl⟩ ⟨w₂, hw⟩
    have h12 : sp l w₂ = sp k w₁ := eV.hom.isOpenEmbedding.injective hw
    have hk := (hsprange k (sp k w₁)).1 ⟨w₁, rfl⟩
    have hl := (hsprange l (sp k w₁)).1 ⟨w₂, h12⟩
    exact (sp k w₁).isPrime.mul_notMem hk hl (by rw [horth k l hkl]; exact Ideal.zero_mem _)

end WeilConjectures.Etale
end

end
