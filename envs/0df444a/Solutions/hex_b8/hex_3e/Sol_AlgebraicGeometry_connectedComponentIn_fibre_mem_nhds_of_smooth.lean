-- Prove2me | solution 1 for AlgebraicGeometry.connectedComponentIn_fibre_mem_nhds_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T23:03:54.539043+00:00
-- url     : https://prove2.me/submissions/d27a972e-3852-4c49-829b-8fa8b17bc7e1

import Mathlib
import Theorems.hex_04.hex_bc.Thm_AlgebraicGeometry_connectedComponentIn_fibre_mem_nhds_of_isDiscreteValuationRing
import Theorems.hex_22.hex_94.Thm_AlgebraicGeometry_isConstructible_connectedComponentIn_fibre_of_smooth
import Theorems.hex_24.hex_0a.Thm_AlgebraicGeometry_mem_connectedComponentIn_fibre_pullback_iff
import Theorems.hex_97.hex_14.Thm_TopologicalSpace_NoetherianSpace_mem_nhds_of_isConstructible_of_forall_isIrreducible
import Theorems.hex_0d.hex_b4.Thm_GlobalTheory_exists_complete_discreteValuationRing_of_specializes

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `AlgebraicGeometry.connectedComponentIn_fibre_mem_nhds_of_smooth`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

/-- $X^0$ is a neighbourhood of each of its points, noetherian case -/
theorem _root_.solution
    {X Y : Scheme.{0}} (f : X ⟶ Y) [Smooth f] [QuasiCompact f] [IsNoetherian Y] [IsNoetherian X]
    (σ : Y ⟶ X) (hσ : σ ≫ f = 𝟙 Y) (x : X)
    (hx0 : x ∈ connectedComponentIn (f ⁻¹' {f x}) (σ (f x))) :
    {z : X | z ∈ connectedComponentIn (f ⁻¹' {f z}) (σ (f z))} ∈ nhds x := by
  refine TopologicalSpace.NoetherianSpace.mem_nhds_of_isConstructible_of_forall_isIrreducible
    (AlgebraicGeometry.isConstructible_connectedComponentIn_fibre_of_smooth f σ hσ) x ?_
  intro T hT hTc hxT
  obtain ⟨x', hx'⟩ := QuasiSober.sober hT hTc
  suffices hx'0 : x' ∈ connectedComponentIn (f ⁻¹' {f x'}) (σ (f x')) by
    intro z hz
    have hz' : z ∈ closure {x'} := hx'.def ▸ hz
    exact closure_mono (Set.singleton_subset_iff.mpr
      (show x' ∈ {z : X | z ∈ connectedComponentIn (f ⁻¹' {f z}) (σ (f z))} ∩ T from
        ⟨hx'0, hx'.mem⟩)) hz'
  by_cases hxx : x' = x
  · rw [hxx]
    exact hx0
  obtain ⟨O, hOd, hOv, -, h, hh0, hh1⟩ :=
    GlobalTheory.exists_complete_discreteValuationRing_of_specializes (hx'.specializes hxT) hxx
  let g : Spec O ⟶ Y := h ≫ f
  have : IsLocallyNoetherian (pullback f g) := inferInstance
  have : CompactSpace ↥(pullback f g) := QuasiCompact.compactSpace_of_compactSpace (pullback.snd f g)
  have : IsNoetherian (pullback f g) := {}
  have hσw : (g ≫ σ) ≫ f = 𝟙 (Spec O) ≫ g := by
    rw [Category.assoc, hσ, Category.comp_id, Category.id_comp]
  let t : Spec O ⟶ pullback f g := pullback.lift h (𝟙 _) (by rw [Category.id_comp])
  have htfst : ∀ p, pullback.fst f g (t p) = h p := fun p => by
    rw [← Scheme.Hom.comp_apply, pullback.lift_fst]
  have htsnd : ∀ p, pullback.snd f g (t p) = p := fun p => by
    rw [← Scheme.Hom.comp_apply, pullback.lift_snd]
    rfl
  have hbc := fun p => AlgebraicGeometry.mem_connectedComponentIn_fibre_pullback_iff f σ hσ g p
  have h1 : pullback.fst f g (t (IsLocalRing.closedPoint O)) = x := by
    rw [← hh1]
    exact htfst _
  have h0 : pullback.fst f g (t (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum O)) = x' := by
    rw [← hh0]
    exact htfst _
  have ht1 := (hbc (t (IsLocalRing.closedPoint O))).mpr (by rw [h1]; exact hx0)
  have hnhds := AlgebraicGeometry.connectedComponentIn_fibre_mem_nhds_of_isDiscreteValuationRing
    (R := O) (pullback.snd f g) (pullback.lift (g ≫ σ) (𝟙 _) hσw) (pullback.lift_snd _ _ _)
    (t (IsLocalRing.closedPoint O)) (htsnd _) ht1
  have hsp : t (⟨⊥, Ideal.isPrime_bot⟩ : PrimeSpectrum O) ⤳ t (IsLocalRing.closedPoint O) :=
    ((PrimeSpectrum.le_iff_specializes _ _).mp
      (show (⊥ : Ideal O) ≤ (IsLocalRing.closedPoint O).asIdeal from bot_le)).map t.continuous
  have ht0 := mem_of_mem_nhds (hsp.nhds_le_nhds hnhds)
  have := (hbc (t ⟨⊥, Ideal.isPrime_bot⟩)).mp ht0
  rwa [h0] at this

end
