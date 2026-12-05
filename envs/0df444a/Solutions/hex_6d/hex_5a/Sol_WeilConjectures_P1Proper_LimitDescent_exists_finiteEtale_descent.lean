-- Prove2me | solution 1 for WeilConjectures.P1Proper.LimitDescent.exists_finiteEtale_descent
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-01T22:30:25.361748+00:00
-- url     : https://prove2.me/submissions/61291e3f-ed02-4213-977a-7c593bf82516

import Mathlib
import Definitions.hex_d4.hex_20.Def_WeilConjectures_P1Proper_LimitDescent
import Theorems.hex_46.hex_37.Thm_WeilConjectures_P1Proper_LimitDescent_exists_fg_allBC_global
import Theorems.hex_08.hex_e2.Thm_AlgebraicGeometry_exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
import Theorems.hex_f8.hex_f0.Thm_AlgebraicGeometry_exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.P1Proper.LimitDescent.exists_finiteEtale_descent`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper.LimitDescent

set_option backward.isDefEq.respectTransparency.types false

universe u

set_option maxHeartbeats 1600000 in

/-- Finite étale covers descend to a finitely generated algebra -/
theorem _root_.solution {A B : Type u} [CommRing A] [IsNoetherianRing A]
    [CommRing B] [Algebra A B] {X : Scheme.{u}} (q : X ⟶ Spec (CommRingCat.of A))
    [QuasiCompact q] [QuasiSeparated q] [LocallyOfFiniteType q]
    {X_B : Scheme.{u}} {pB : X_B ⟶ X} {sB : X_B ⟶ Spec (CommRingCat.of B)}
    (hB : IsPullback pB sB q (Spec.map (CommRingCat.ofHom (algebraMap A B))))
    {U : Scheme.{u}} (G : U ⟶ X_B) [IsFinite G] [Etale G] :
    ∃ (C : Type u) (_ : CommRing C) (_ : Algebra A C) (_ : Algebra.FiniteType A C)
      (τ : C →ₐ[A] B) (X_C : Scheme.{u}) (pC : X_C ⟶ X) (sC : X_C ⟶ Spec (CommRingCat.of C)),
      IsPullback pC sC q (Spec.map (CommRingCat.ofHom (algebraMap A C))) ∧
      ∃ (ρ : X_B ⟶ X_C) (U_C : Scheme.{u}) (gC : U_C ⟶ X_C) (π : U ⟶ U_C),
        ρ ≫ pC = pB ∧ ρ ≫ sC = sB ≫ Spec.map (CommRingCat.ofHom τ.toRingHom) ∧
        IsFinite gC ∧ Etale gC ∧ IsPullback π G gC ρ := by
  classical

  have : QuasiCompact sB := MorphismProperty.of_isPullback hB inferInstance
  have : QuasiSeparated sB := MorphismProperty.of_isPullback hB inferInstance
  have : LocallyOfFinitePresentation q := inferInstance
  have : LocallyOfFinitePresentation sB := MorphismProperty.of_isPullback hB inferInstance

  obtain ⟨T₁, hT₁, -, U₁, f₀, π₁, hf₀p, hf₀c, hf₀s, sq₁⟩ :=
    exists_fg_subalgebra_isPullback_of_locallyOfFinitePresentation (A₀ := A) (A := B) (G ≫ sB) ∅

  set ι₁ := Spec.map (CommRingCat.ofHom (algebraMap A T₁)) with hι₁
  set f₂ := pullback.snd q ι₁ with hf₂
  have htow₁ : Spec.map (CommRingCat.ofHom (algebraMap A B)) =
      Spec.map (CommRingCat.ofHom (algebraMap T₁ B)) ≫ ι₁ := specMap_algebraMap_tower
  have hρ₁ : pB ≫ q = (sB ≫ Spec.map (CommRingCat.ofHom (algebraMap T₁ B))) ≫ ι₁ := by
    rw [hB.w, htow₁, Category.assoc]
  set ρ₁ := pullback.lift pB (sB ≫ Spec.map (CommRingCat.ofHom (algebraMap T₁ B))) hρ₁
  have sqX₁ : IsPullback ρ₁ sB f₂ (Spec.map (CommRingCat.ofHom (algebraMap T₁ B))) :=
    IsPullback.of_right (by rw [pullback.lift_fst, ← htow₁]; exact hB) (pullback.lift_snd _ _ _)
      (IsPullback.of_hasPullback q ι₁)

  let g : pullback f₀ (Spec.map (CommRingCat.ofHom (algebraMap T₁ B))) ⟶
      pullback f₂ (Spec.map (CommRingCat.ofHom (algebraMap T₁ B))) :=
    sq₁.isoPullback.inv ≫ G ≫ sqX₁.isoPullback.hom
  have hg : g ≫ pullback.snd f₂ _ = pullback.snd f₀ _ := by
    simp only [g, Category.assoc, IsPullback.isoPullback_hom_snd]
    exact sq₁.isoPullback_inv_snd
  have : ∀ _ : PUnit.{u + 1}, QuasiCompact f₀ := fun _ ↦ hf₀c
  have : ∀ _ : PUnit.{u + 1}, QuasiSeparated f₀ := fun _ ↦ hf₀s
  have : ∀ _ : PUnit.{u + 1}, LocallyOfFinitePresentation f₂ := fun _ ↦ inferInstance
  obtain ⟨T₂, hT₂, -, g₀, hg₀, hcompat⟩ :=
    exists_fg_subalgebra_forall_hom_pullback_of_hom_pullback_of_locallyOfFinitePresentation
      (A₀ := T₁) (A := B) (ι := PUnit.{u + 1}) (fun _ ↦ f₀) (fun _ ↦ f₂) (fun _ ↦ g) (fun _ ↦ hg) ∅

  let j12 : Spec (CommRingCat.of T₂) ⟶ Spec (CommRingCat.of T₁) :=
    Spec.map (CommRingCat.ofHom (algebraMap T₁ T₂))
  let j2B : Spec (CommRingCat.of B) ⟶ Spec (CommRingCat.of T₂) :=
    Spec.map (CommRingCat.ofHom (algebraMap T₂ B))
  let fZ := pullback.snd f₂ j12
  have htow₂ : Spec.map (CommRingCat.ofHom (algebraMap T₁ B)) = j2B ≫ j12 :=
    specMap_algebraMap_tower (R := T₁) (S := T₂) (T := B)
  obtain ⟨G₀, hG₀⟩ : ∃ G₀, G₀ = g₀ PUnit.unit := ⟨_, rfl⟩
  have hG₀f : G₀ ≫ fZ = pullback.snd f₀ j12 := hG₀ ▸ hg₀ PUnit.unit
  have sqY := isPullback_pullback_tower f₀ j12 j2B _ htow₂
  have sqZ := isPullback_pullback_tower f₂ j12 j2B _ htow₂
  let q₁ := pullback.lift (pullback.fst f₀ (Spec.map (CommRingCat.ofHom (algebraMap T₁ B))))
    (pullback.snd f₀ _ ≫ j2B) (by rw [pullback.condition, htow₂, Category.assoc])
  let q₂ := pullback.lift (pullback.fst f₂ (Spec.map (CommRingCat.ofHom (algebraMap T₁ B))))
    (pullback.snd f₂ _ ≫ j2B) (by rw [pullback.condition, htow₂, Category.assoc])
  have hcomp : q₁ ≫ G₀ = g ≫ q₂ := hG₀ ▸
    hcompat PUnit.unit q₁ q₂ (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
      (pullback.lift_fst _ _ _) (pullback.lift_snd _ _ _)
  have sqTop : IsPullback q₁ g G₀ q₂ :=
    IsPullback.of_bot (by rw [hg, hG₀f]; exact sqY) hcomp sqZ

  have : Algebra.FiniteType A T₁ := (Subalgebra.fg_iff_finiteType _).mp hT₁
  have : Algebra.FiniteType T₁ T₂ := (Subalgebra.fg_iff_finiteType _).mp hT₂
  have : Algebra.FiniteType A T₂ := Algebra.FiniteType.trans (S := T₁) ‹_› ‹_›
  have : IsNoetherianRing T₂ := Algebra.FiniteType.isNoetherianRing A T₂
  have : LocallyOfFiniteType (G₀ ≫ fZ) := by rw [hG₀f]; infer_instance
  have : QuasiCompact (G₀ ≫ fZ) := by rw [hG₀f]; infer_instance
  have : QuasiSeparated (G₀ ≫ fZ) := by rw [hG₀f]; infer_instance
  have : LocallyOfFiniteType G₀ := locallyOfFiniteType_of_comp G₀ fZ
  have : QuasiCompact G₀ := QuasiCompact.of_comp G₀ fZ
  have : QuasiSeparated G₀ := QuasiSeparated.of_comp G₀ fZ
  have hgFE : FinEt g := ⟨inferInstance, inferInstance⟩
  obtain ⟨T₃, hT₃, H₃⟩ := exists_fg_allBC_global (R₀ := T₂) (B := B) G₀ fZ sqZ
    (allBC_of_isPullback sqTop hgFE)
  let j23 : Spec (CommRingCat.of T₃) ⟶ Spec (CommRingCat.of T₂) :=
    Spec.map (CommRingCat.ofHom (algebraMap T₂ T₃))
  have hAll := H₃ T₃ le_rfl (pullback.fst fZ j23) (pullback.snd fZ j23)
    (IsPullback.of_hasPullback fZ j23)
  have hgC := hAll _ _ (IsPullback.of_hasPullback G₀ (pullback.fst fZ j23))
  have : Algebra.FiniteType T₂ T₃ := (Subalgebra.fg_iff_finiteType _).mp hT₃
  have hC : Algebra.FiniteType A T₃ := Algebra.FiniteType.trans (S := T₂) ‹_› ‹_›
  have hXC : IsPullback (pullback.fst fZ j23 ≫ pullback.fst f₂ j12 ≫ pullback.fst q ι₁)
      (pullback.snd fZ j23) q (Spec.map (CommRingCat.ofHom (algebraMap A T₃))) := by
    have e : Spec.map (CommRingCat.ofHom (algebraMap A T₃)) = (j23 ≫ j12) ≫ ι₁ := by
      rw [hι₁, specMap_algebraMap_tower (R := A) (S := T₂) (T := T₃),
        specMap_algebraMap_tower (R := A) (S := T₁) (T := T₂), Category.assoc]
    rw [e, ← Category.assoc]
    exact ((IsPullback.of_hasPullback fZ j23).paste_horiz (IsPullback.of_hasPullback f₂ j12)).paste_horiz
      (IsPullback.of_hasPullback q ι₁)
  have hj3B : j2B = Spec.map (CommRingCat.ofHom (algebraMap T₃ B)) ≫ j23 :=
    specMap_algebraMap_tower (R := T₂) (S := T₃) (T := B)
  have hρ : (sqX₁.isoPullback.hom ≫ q₂) ≫ fZ =
      (sB ≫ Spec.map (CommRingCat.ofHom (algebraMap T₃ B))) ≫ j23 := by
    rw [Category.assoc, sqZ.w, ← Category.assoc, IsPullback.isoPullback_hom_snd, Category.assoc,
      ← hj3B]
  obtain ⟨ρ, hρfst, hρsnd⟩ : ∃ ρ : X_B ⟶ pullback fZ j23,
      ρ ≫ pullback.fst fZ j23 = sqX₁.isoPullback.hom ≫ q₂ ∧
      ρ ≫ pullback.snd fZ j23 = sB ≫ Spec.map (CommRingCat.ofHom (algebraMap T₃ B)) :=
    ⟨pullback.lift _ _ hρ, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have hπ : (sq₁.isoPullback.hom ≫ q₁) ≫ G₀ = (G ≫ ρ) ≫ pullback.fst fZ j23 := by
    rw [Category.assoc, hcomp]
    simp only [g, Category.assoc, Iso.hom_inv_id_assoc, hρfst]
  obtain ⟨π, hπfst, hπsnd⟩ : ∃ π : U ⟶ pullback G₀ (pullback.fst fZ j23),
      π ≫ pullback.fst G₀ (pullback.fst fZ j23) = sq₁.isoPullback.hom ≫ q₁ ∧
      π ≫ pullback.snd G₀ (pullback.fst fZ j23) = G ≫ ρ :=
    ⟨pullback.lift _ _ hπ, pullback.lift_fst _ _ _, pullback.lift_snd _ _ _⟩
  have sqIso : IsPullback sq₁.isoPullback.hom G g sqX₁.isoPullback.hom :=
    IsPullback.of_horiz_isIso ⟨by simp only [g, Iso.hom_inv_id_assoc]⟩
  have sqBig : IsPullback (π ≫ pullback.fst G₀ (pullback.fst fZ j23)) G G₀
      (ρ ≫ pullback.fst fZ j23) := by
    rw [hπfst, hρfst]
    exact sqIso.paste_horiz sqTop
  have hq₂fst : q₂ ≫ pullback.fst f₂ j12 =
      pullback.fst f₂ (Spec.map (CommRingCat.ofHom (algebraMap T₁ B))) := pullback.lift_fst _ _ _
  have hρ₁fst : ρ₁ ≫ pullback.fst q ι₁ = pB := pullback.lift_fst _ _ _
  refine ⟨T₃, inferInstance, inferInstance, hC, T₃.val.restrictScalars A, _, _, _, hXC, ρ, _,
    pullback.snd G₀ (pullback.fst fZ j23), π, ?_, ?_, hgC.1, hgC.2,
    IsPullback.of_right sqBig hπsnd (IsPullback.of_hasPullback _ _)⟩
  · rw [← Category.assoc, hρfst, Category.assoc, ← Category.assoc q₂, hq₂fst,
      ← Category.assoc, IsPullback.isoPullback_hom_fst, hρ₁fst]
  · rw [hρsnd]
    rfl

end WeilConjectures.P1Proper.LimitDescent
end

end
