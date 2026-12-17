-- Prove2me | solution 1 for GlobalTheory.T.isolated_in_fibre_of_etale_restriction
-- status  : ACCEPTED   (prove)
-- author  : @soRaX-dot-curiou5
-- created : 2026-12-14T09:30:37.396339+00:00
-- url     : https://prove2.me/submissions/497610d1-09b0-48c0-83b8-8edfe29894b6

import Mathlib
set_option maxHeartbeats 400000

open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField

theorem solution : ∀ (M W : Scheme.{0}) (f : M ⟶ W) (U : W.Opens), Etale (f ∣_ U) → ∀ z : M, f z ∈ U → ∃ V : M.Opens, z ∈ V ∧ ∀ y ∈ V, f y = f z → y = z := by
  intro M W f U hE z hz
  have etale_qf : ∀ {R S : Type} [CommRing R] [CommRing S] (f : R →+* S), f.Etale → f.QuasiFinite := by
    intro R S _ _ f hf
    letI := f.toAlgebra
    have : Algebra.Etale R S := hf
    have : Algebra.FormallyUnramified R S := inferInstance
    have : Algebra.EssFiniteType R S := inferInstance
    show @Algebra.QuasiFinite R S _ _ f.toAlgebra
    infer_instance
  have hqf : LocallyQuasiFinite (f ∣_ U) := by
    rw [HasRingHomProperty.iff_appLE (P := @LocallyQuasiFinite)]
    intro U' V' e
    have h := HasRingHomProperty.appLE (@Etale) (f ∣_ U) hE U' V' e
    exact etale_qf _ h
  set y : U := ⟨f z, hz⟩ with hy
  have hdisc := Scheme.Hom.isDiscrete_preimage_singleton (f ∣_ U) y
  set z' : (f ⁻¹ᵁ U : M.Opens) := ⟨z, hz⟩ with hz'
  have hzmem : z' ∈ (f ∣_ U) ⁻¹' {y} := by
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    apply Subtype.ext
    exact morphismRestrict_base_coe f U z'
  haveI := hdisc.to_subtype
  have hopen : IsOpen ({⟨z', hzmem⟩} : Set ((f ∣_ U) ⁻¹' {y})) := isOpen_discrete _
  rw [isOpen_induced_iff] at hopen
  obtain ⟨T, hT, hTeq⟩ := hopen
  have hVopen : IsOpen (Subtype.val '' T : Set M) :=
    IsOpen.isOpenMap_subtype_val (f ⁻¹ᵁ U).isOpen T hT
  refine ⟨⟨_, hVopen⟩, ?_, ?_⟩
  · refine ⟨z', ?_, rfl⟩
    have : (⟨z', hzmem⟩ : (f ∣_ U) ⁻¹' {y}) ∈ Subtype.val ⁻¹' T := by
      rw [hTeq]; rfl
    exact this
  · intro y' hy' hfy
    obtain ⟨t, htT, rfl⟩ := hy'
    have htm : t ∈ (f ∣_ U) ⁻¹' {y} := by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]
      apply Subtype.ext
      exact (morphismRestrict_base_coe f U t).trans hfy
    have : (⟨t, htm⟩ : (f ∣_ U) ⁻¹' {y}) ∈ Subtype.val ⁻¹' T := htT
    rw [hTeq] at this
    have h2 : t = z' := congrArg Subtype.val this
    rw [h2]
