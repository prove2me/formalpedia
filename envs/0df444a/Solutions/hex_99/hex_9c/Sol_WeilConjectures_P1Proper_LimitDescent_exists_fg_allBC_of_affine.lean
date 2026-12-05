-- Prove2me | solution 1 for WeilConjectures.P1Proper.LimitDescent.exists_fg_allBC_of_affine
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-11-30T19:35:34.591298+00:00
-- url     : https://prove2.me/submissions/c81511d8-f093-41af-b15a-560c51da4026

import Mathlib
import Definitions.hex_00.hex_53.Def_WeilConjectures_P1Proper_LimitDescentScheme
import Definitions.hex_80.hex_92.Def_WeilConjectures_P1Proper_TensorBaseChangeLimit
import Theorems.hex_40.hex_99.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_finite_etale
import Theorems.hex_7f.hex_0a.Thm_AlgebraicGeometry_exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.LimitDescent.exists_fg_allBC_of_affine`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TensorProduct

namespace WeilConjectures.P1Proper.LimitDescent

set_option backward.isDefEq.respectTransparency.types false

universe u

section Affine

variable {R₀ : Type u} [CommRing R₀] {B : Type u} [CommRing B] [Algebra R₀ B]

/-- Finite étaleness descends to a finitely generated subalgebra (affine base) -/
theorem _root_.solution [IsNoetherianRing R₀] (R : Type u) [CommRing R]
    [Algebra R₀ R] [Algebra.FiniteType R₀ R] {W : Scheme.{u}} (h : W ⟶ Spec (CommRingCat.of R))
    [QuasiCompact h] [QuasiSeparated h] [LocallyOfFiniteType h]
    (hB : AllBC FinEt h (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[R₀] B))))) :
    ∃ T : Subalgebra R₀ B, T.FG ∧ ∀ T' : Subalgebra R₀ B, T ≤ T' →
      AllBC FinEt h (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[R₀] T')))) := by
  classical

  have hPB := hB _ _ (IsPullback.of_hasPullback h
    (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[R₀] B)))))
  have : IsFinite (pullback.snd h (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[R₀] B))))) :=
    hPB.1
  have : IsAffine (pullback h (Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[R₀] B))))) :=
    isAffine_of_isAffineHom (pullback.snd h _)
  set f := h ≫ Spec.map (CommRingCat.ofHom (algebraMap R₀ R)) with hf
  have : IsAffine (pullback f (Spec.map (CommRingCat.ofHom (algebraMap R₀ B)))) :=
    IsAffine.of_isIso (isPullback_pullback_tensor R B h).isoPullback.inv

  obtain ⟨T₁, hT₁, -, hAff⟩ := exists_fg_subalgebra_isAffine_pullback_of_isAffine_pullback
    (A₀ := R₀) (A := B) f ∅
  set ι₁ := Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[R₀] T₁))) with hι₁
  have : IsAffine (pullback h ι₁) :=
    IsAffine.of_isIso (isPullback_pullback_tensor R T₁ h).isoPullback.hom

  set R₁ := R ⊗[R₀] T₁
  let W₁ := pullback h ι₁
  let S : CommRingCat.{u} := Γ(W₁, ⊤)
  let φ : CommRingCat.of R₁ ⟶ S := Spec.preimage (W₁.isoSpec.inv ≫ pullback.snd h ι₁)
  have hφ : Spec.map φ = W₁.isoSpec.inv ≫ pullback.snd h ι₁ := Spec.map_preimage _
  let _ : Algebra R₁ S := φ.hom.toAlgebra
  have hφa : CommRingCat.ofHom (algebraMap R₁ S) = φ := rfl
  have : Algebra.FiniteType R₀ T₁ := (Subalgebra.fg_iff_finiteType T₁).mp hT₁
  have : Algebra.FiniteType R₀ R₁ := Algebra.FiniteType.trans (S := R) ‹_› inferInstance
  have : Algebra.FiniteType R₁ S := by
    have : LocallyOfFiniteType (Spec.map φ) := by rw [hφ]; infer_instance
    have := (HasRingHomProperty.Spec_iff (P := @LocallyOfFiniteType)).mp this
    exact this
  have sqS : IsPullback (W₁.isoSpec.inv ≫ pullback.fst h ι₁) (Spec.map φ) h ι₁ :=
    (IsPullback.of_hasPullback h ι₁).of_iso W₁.isoSpec (Iso.refl _) (Iso.refl _) (Iso.refl _)
      (by simp) (by simp [hφ]) (by simp) (by simp)

  have key := fun (C : Type u) [CommRing C] [Algebra R₀ C] ↦
    finEt_tensor_iff_allBC (R₀ := R₀) R₁ C (S := S) h ι₁ (hφa ▸ sqS)

  let ψ : R ⊗[R₀] B →ₐ[R] R₁ ⊗[R₀] B :=
    Algebra.TensorProduct.lift (Algebra.ofId R (R₁ ⊗[R₀] B))
      (Algebra.TensorProduct.includeRight (R := R₀) (A := R₁)) fun _ _ ↦
        Commute.all (S := R₁ ⊗[R₀] B) _ _
  have hψ : Spec.map (CommRingCat.ofHom (algebraMap R₁ (R₁ ⊗[R₀] B))) ≫ ι₁ =
      Spec.map (CommRingCat.ofHom ψ.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[R₀] B))) := by
    rw [hι₁, specMap_comp_specMap, specMap_comp_specMap]
    congr 2
    rw [← IsScalarTower.algebraMap_eq]
    exact (ψ.comp_algebraMap).symm
  obtain ⟨T₂, hT₂, H₂⟩ := exists_fg_finite_etale (R₀ := R₀) (B := B) (R := R₁) (S := S)
    ((key B).mpr (hψ ▸ allBC_comp hB _)).1 ((key B).mpr (hψ ▸ allBC_comp hB _)).2

  refine ⟨T₁ ⊔ T₂, hT₁.sup hT₂, fun T' hT' ↦ ?_⟩
  have h₁ : T₁ ≤ T' := le_sup_left.trans hT'
  have h₂ : T₂ ≤ T' := le_sup_right.trans hT'
  have H := (key T').mp (H₂ T' h₂)
  let χ : R₁ ⊗[R₀] T' →ₐ[R] R ⊗[R₀] T' :=
    Algebra.TensorProduct.lift (rmap (R := R) (Subalgebra.inclusion h₁))
      (Algebra.TensorProduct.includeRight (R := R₀) (A := R)) fun _ _ ↦
        Commute.all (S := R ⊗[R₀] T') _ _
  have hχ : Spec.map (CommRingCat.ofHom (algebraMap R (R ⊗[R₀] T'))) =
      Spec.map (CommRingCat.ofHom χ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (algebraMap R₁ (R₁ ⊗[R₀] T'))) ≫ ι₁) := by
    rw [hι₁, specMap_comp_specMap, specMap_comp_specMap]
    congr 2
    rw [← IsScalarTower.algebraMap_eq]
    exact (χ.comp_algebraMap).symm
  rw [hχ]
  exact allBC_comp H _

end Affine

end WeilConjectures.P1Proper.LimitDescent
end

end
