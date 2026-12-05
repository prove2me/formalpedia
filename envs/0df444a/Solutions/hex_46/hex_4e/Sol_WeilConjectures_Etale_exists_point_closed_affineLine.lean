-- Prove2me | solution 1 for WeilConjectures.Etale.exists_point_closed_affineLine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-02T15:35:02.087473+00:00
-- url     : https://prove2.me/submissions/e34969bd-3df5-400f-9221-2c0300dc2d51

import Mathlib
import Definitions.hex_6d.hex_25.Def_WeilConjectures_PoincareDuality_AcycLocal

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.exists_point_closed_affineLine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open WeilConjectures.PoincareDuality.AcycLocal (piA1)

open WeilConjectures in

/-- A point over a closed point, closed in the affine line over a local ring -/
theorem _root_.solution {B O : Type} [CommRing B] [CommRing O]
    [IsLocalRing O] (φ : B →+* O) {W₀ X : Scheme.{0}} (f₀ : W₀ ⟶ Spec (.of B)) (fst : X ⟶ W₀)
    (π : X ⟶ Spec (.of O)) (H : IsPullback fst π f₀ (Spec.map (CommRingCat.ofHom φ)))
    [LocallyOfFiniteType π] (c : X ⟶ Spec (.of O[X])) [LocallyOfFiniteType c]
    (hc : c ≫ piA1 O = π) (w₀ : W₀) (hw₀ : IsClosed ({w₀} : Set W₀))
    (hm : f₀ w₀ = Spec.map (CommRingCat.ofHom φ) (IsLocalRing.closedPoint O)) :
    ∃ z : X, fst z = w₀ ∧ π z = IsLocalRing.closedPoint O ∧ IsClosed ({c z} : Set (Spec (.of O[X]))) := by
  let m : Spec (.of O) := IsLocalRing.closedPoint O

  obtain ⟨p, hp1, hp2⟩ := Scheme.Pullback.exists_preimage_pullback
    (f := f₀) (g := Spec.map (CommRingCat.ofHom φ)) w₀ m hm
  let z0 : X := H.isoPullback.inv p
  have hz01 : fst z0 = w₀ := by
    rw [← hp1, ← H.isoPullback_inv_fst]; rfl
  have hz02 : π z0 = m := by
    rw [← hp2, ← H.isoPullback_inv_snd]; rfl

  let ι := π.fiberι m
  let Z : Set (π.fiber m) := ι ⁻¹' (fst ⁻¹' {w₀})
  have hz0 : z0 ∈ Set.range ι := by
    rw [Scheme.Hom.range_fiberι]; exact hz02
  obtain ⟨z0', hz0'⟩ := hz0
  have hZne : Z.Nonempty := ⟨z0', by simp [Z, hz0', hz01]⟩
  have hZc : IsClosed Z :=
    (hw₀.preimage fst.continuous).preimage ι.continuous
  obtain ⟨z', hz'Z, hz'c⟩ := nonempty_inter_closedPoints hZne hZc.isLocallyClosed

  have hmc : IsClosed ({m} : Set (Spec (.of O))) := IsLocalRing.isClosed_singleton_closedPoint O
  have : IsClosedImmersion ((Spec (.of O)).fromSpecResidueField m) :=
    isClosed_singleton_iff_isClosedImmersion.mp hmc
  let ιA := (piA1 O).fiberι m
  have : IsClosedImmersion ιA := inferInstanceAs (IsClosedImmersion (pullback.fst _ _))
  have : LocallyOfFiniteType (piA1 O) := by
    change LocallyOfFiniteType (Spec.map (CommRingCat.ofHom (algebraMap O O[X])))
    rw [HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)]
    exact RingHom.finiteType_algebraMap.mpr inferInstance
  let c' : π.fiber m ⟶ (piA1 O).fiber m :=
    pullback.map π _ (piA1 O) _ c (𝟙 _) (𝟙 _) (by simp [hc]) (by simp)
  have hc'ι : c' ≫ ιA = ι ≫ c := pullback.lift_fst _ _ _
  have hc'f : c' ≫ (piA1 O).fiberToSpecResidueField m = π.fiberToSpecResidueField m := by
    exact (pullback.lift_snd _ _ _).trans (Category.comp_id _)
  have : LocallyOfFiniteType (π.fiberToSpecResidueField m) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd _ _))
  have : LocallyOfFiniteType c' := by
    have : LocallyOfFiniteType (c' ≫ (piA1 O).fiberToSpecResidueField m) := by
      rw [hc'f]; infer_instance
    exact locallyOfFiniteType_of_comp c' ((piA1 O).fiberToSpecResidueField m)
  have hy : IsClosed ({c' z'} : Set ((piA1 O).fiber m)) :=
    c'.closePoints_subset_preimage_closedPoints hz'c
  refine ⟨ι z', hz'Z, ?_, ?_⟩
  · have := congrArg (fun f => f z') (π.fiber_fac m)
    simp only [Scheme.Hom.comp_apply] at this
    rw [this, Scheme.fromSpecResidueField_apply]
  · have hcz : c (ι z') = ιA (c' z') := by
      rw [← Scheme.Hom.comp_apply, ← hc'ι, Scheme.Hom.comp_apply]
    rw [hcz, ← Set.image_singleton]
    exact ιA.isClosedEmbedding.isClosedMap _ hy
end

end
