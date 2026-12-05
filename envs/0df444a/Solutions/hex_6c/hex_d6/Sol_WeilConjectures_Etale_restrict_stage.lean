-- Prove2me | solution 1 for WeilConjectures.Etale.restrict_stage
-- status  : ACCEPTED   (prove)
-- author  : @Idealson
-- created : 2026-12-03T18:40:55.816782+00:00
-- url     : https://prove2.me/submissions/bac1518e-b3ad-436f-a600-ba0e2d027e66

import Mathlib
import Definitions.hex_d9.hex_35.Def_WeilConjectures_PoincareDuality_FundSuccCore
import Theorems.hex_20.hex_d8.Thm_WeilConjectures_Etale_higher_shriekGenMap_baseChange
import Theorems.hex_63.hex_d5.Thm_WeilConjectures_Etale_isIso_higherShriekBaseChange_of_etale

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-!
# Solution of `WeilConjectures.Etale.restrict_stage`

Self-contained proof: it imports only Mathlib, the `Definitions` files and the statements of the nodes it uses; the auxiliary lemmas are inlined.
-/

set_option autoImplicit false

section

set_option autoImplicit false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry FiniteFields.Etale WeilConjectures.Etale WeilConjectures.PoincareDuality WeilConjectures.PoincareDuality.FundSucc WeilConjectures.P1Proper.ElemFib

namespace WeilConjectures.Etale

namespace RSLs5

open WeilConjectures.CurveTrace.ParallelComponents.Pasting (shriekCartesianIso)

private theorem exists_bc {X T T₁ T₂ : Scheme.{0}} (f : X ⟶ T) (g₁ : T₁ ⟶ T) (v : T₂ ⟶ T₁)
    (g₂ : T₂ ⟶ T) (hg : g₂ = v ≫ g₁) :
    ∃ i : pullback f g₂ ⟶ pullback f g₁,
      IsPullback i (pullback.snd f g₂) (pullback.snd f g₁) v ∧
        i ≫ pullback.fst f g₁ = pullback.fst f g₂ := by
  subst hg
  exact ⟨pullback.lift (pullback.fst f (v ≫ g₁)) (pullback.snd f (v ≫ g₁) ≫ v)
      (by rw [pullback.condition, Category.assoc]),
    IsPullback.of_right (by rw [pullback.lift_fst]; exact IsPullback.of_hasPullback f (v ≫ g₁))
      (pullback.lift_snd _ _ _) (IsPullback.of_hasPullback f g₁), pullback.lift_fst _ _ _⟩

private theorem exists_pt {P X Y Z : Scheme.{0}} {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z}
    {g : Y ⟶ Z} (H : IsPullback fst snd f g) (x : X) (y : Y) (h : f x = g y) :
    ∃ z : P, fst z = x ∧ snd z = y := by
  obtain ⟨z, h1, h2⟩ := Scheme.Pullback.exists_preimage_pullback x y h
  refine ⟨H.isoPullback.inv z, ?_, ?_⟩
  · rw [← Scheme.Hom.comp_apply, H.isoPullback_inv_fst, h1]
  · rw [← Scheme.Hom.comp_apply, H.isoPullback_inv_snd, h2]

private def lamIso (ℓ : ℕ) [Fact ℓ.Prime] {Y Y' : Scheme.{0}} (v : Y' ⟶ Y) (ν : ℕ) :
    (smallEtalePullback v).obj (shriekGen ℓ (𝟙 Y) ν) ≅ shriekGen ℓ (𝟙 Y') ν :=
  (smallEtalePullback v).mapIso (shriekGenIso ℓ (𝟙 Y) ν) ≪≫
    (shriekCartesianIso (𝟙 Y) v v (𝟙 Y') (IsPullback.of_id_snd (f := v))).app _ ≪≫
    (shriek (𝟙 Y')).mapIso (constIso v _) ≪≫ (shriekGenIso ℓ (𝟙 Y') ν).symm

end RSLs5

open RSLs5 in

/-- Passing the relative step to a finer étale stage -/
theorem _root_.solution (ℓ : ℕ) [Fact ℓ.Prime] {B : Type} [CommRing B] (D : ElemFibData B)
    {W : Scheme.{0}} (e : W ⟶ D.X) [IsOpenImmersion e] {W₀ : Scheme.{0}} (j₀ : W₀ ⟶ W)
    [AlgebraicGeometry.Etale j₀] (w₀ : W₀) {B₁ B₂ : Type} [CommRing B₁] [CommRing B₂]
    (φ₁ : B →+* B₁) (χ : B₁ →+* B₂) (φ₂ : B →+* B₂) (hφ : φ₂ = χ.comp φ₁)
    [AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom χ))]
    {U : Scheme.{0}} (j₁ : U ⟶ bcW₀ D e j₀ φ₁) [AlgebraicGeometry.Etale j₁] [IsAffine U] (u : U)
    (hu : pullback.fst j₀ _ (j₁ u) = w₀) (y : Spec (.of B₂))
    (hy : Spec.map (CommRingCat.ofHom χ) y = bcPi D e j₀ φ₁ (j₁ u)) (ν : ℕ) :
    ∃ (U' : Scheme.{0}) (j₂ : U' ⟶ bcW₀ D e j₀ φ₂) (_ : AlgebraicGeometry.Etale j₂) (u' : U'),
      IsAffine U' ∧ pullback.fst j₀ _ (j₂ u') = w₀ ∧ bcPi D e j₀ φ₂ (j₂ u') = y ∧
      (∀ q, (smallEtalePullback (Spec.map (CommRingCat.ofHom χ))).map
          ((bcHigher D e φ₁ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ₁) j₁ ν)) = 0 →
        (bcHigher D e φ₂ q).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ₂) j₂ ν) = 0) ∧
      ((∃ (α : (smallEtalePullback (Spec.map (CommRingCat.ofHom χ))).obj
            ((bcHigher D e φ₁ 2).obj (shriekGen ℓ (j₁ ≫ bcJ₀ D e j₀ φ₁) ν)) ⟶
            (smallEtalePullback (Spec.map (CommRingCat.ofHom χ))).obj
              (shriekGen ℓ (𝟙 (Spec (.of B₁))) ν))
          (β : (smallEtalePullback (Spec.map (CommRingCat.ofHom χ))).obj
              (shriekGen ℓ (𝟙 (Spec (.of B₁))) ν) ⟶
            (smallEtalePullback (Spec.map (CommRingCat.ofHom χ))).obj
              ((bcHigher D e φ₁ 2).obj (shriekGen ℓ (bcJ₀ D e j₀ φ₁) ν))),
          α ≫ β = (smallEtalePullback (Spec.map (CommRingCat.ofHom χ))).map
            ((bcHigher D e φ₁ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ₁) j₁ ν))) →
        ∃ (α : (bcHigher D e φ₂ 2).obj (shriekGen ℓ (j₂ ≫ bcJ₀ D e j₀ φ₂) ν) ⟶
            shriekGen ℓ (𝟙 (Spec (.of B₂))) ν)
          (β : shriekGen ℓ (𝟙 (Spec (.of B₂))) ν ⟶
            (bcHigher D e φ₂ 2).obj (shriekGen ℓ (bcJ₀ D e j₀ φ₂) ν)),
          α ≫ β = (bcHigher D e φ₂ 2).map (shriekGenMap ℓ (bcJ₀ D e j₀ φ₂) j₂ ν)) := by
  subst hφ
  have hS : Spec.map (CommRingCat.ofHom (χ.comp φ₁)) =
      Spec.map (CommRingCat.ofHom χ) ≫ Spec.map (CommRingCat.ofHom φ₁) := by
    rw [CommRingCat.ofHom_comp, Spec.map_comp]
  obtain ⟨iP, hP, hPf⟩ := exists_bc D.f (Spec.map (CommRingCat.ofHom φ₁))
    (Spec.map (CommRingCat.ofHom χ)) _ hS
  obtain ⟨iW, hJ, hJf⟩ := exists_bc e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ₁))) iP _
    hPf.symm
  obtain ⟨iW₀, hA, hAf⟩ := exists_bc j₀
    (pullback.fst e (pullback.fst D.f (Spec.map (CommRingCat.ofHom φ₁)))) iW _ hJf.symm
  have hH := IsPullback.of_hasPullback j₁ iW₀
  have hE : AlgebraicGeometry.Etale (pullback.snd j₁ iW₀) := inferInstance
  have hv : IsAffineHom (Spec.map (CommRingCat.ofHom χ)) := inferInstance
  have hiP : IsAffineHom iP :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) hP.flip hv
  have hiW : IsAffineHom iW :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) hJ.flip hiP
  have hiW₀ : IsAffineHom iW₀ :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) hA.flip hiW
  have hx : IsAffineHom (pullback.fst j₁ iW₀) :=
    MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := @IsAffineHom) hH.flip hiW₀
  have hAff : IsAffine (pullback j₁ iW₀) := isAffine_of_isAffineHom (pullback.fst j₁ iW₀)
  obtain ⟨zP, hzP1, hzP2⟩ := exists_pt hP (bcE D e φ₁ (bcJ₀ D e j₀ φ₁ (j₁ u))) y
    (hy.symm ▸ rfl)
  obtain ⟨zW, hzW1, hzW2⟩ := exists_pt hJ (bcJ₀ D e j₀ φ₁ (j₁ u)) zP hzP1.symm
  obtain ⟨z₀, hz₀1, hz₀2⟩ := exists_pt hA (j₁ u) zW hzW1.symm
  obtain ⟨u', hu'1, hu'2⟩ := exists_pt hH u z₀ hz₀1.symm
  have hF₁ : ∀ q, RfShriek.higher (bcE D e φ₁) (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ₁))) q =
      bcHigher D e φ₁ q := fun _ ↦ rfl
  have hF₂ : ∀ q, RfShriek.higher (bcE D e (χ.comp φ₁))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (χ.comp φ₁)))) q =
        bcHigher D e (χ.comp φ₁) q := fun _ ↦ rfl
  refine ⟨pullback j₁ iW₀, pullback.snd j₁ iW₀, hE, u', hAff, ?_, ?_, ?_, ?_⟩
  · rw [← hAf, Scheme.Hom.comp_apply, hu'2, hz₀1, hu]
  · simp only [bcPi, Scheme.Hom.comp_apply]
    rw [hu'2, hz₀2, hzW2, hzP2]
  · intro q hq
    have := isIso_higherShriekBaseChange_of_etale (bcE D e φ₁)
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ₁))) (bcE D e (χ.comp φ₁))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (χ.comp φ₁)))) hJ hP q
    have H := higher_shriekGenMap_baseChange ℓ (bcE D e φ₁)
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ₁))) (bcE D e (χ.comp φ₁))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (χ.comp φ₁)))) hJ hP q (bcJ₀ D e j₀ φ₁)
      (bcJ₀ D e j₀ (χ.comp φ₁)) j₁ (pullback.snd j₁ iW₀) hA hH ν
    rw [hF₁ q, hF₂ q] at H
    obtain ⟨α, β, hαβ⟩ := H
    rw [hαβ, hq, Limits.zero_comp, Limits.comp_zero]
  · rintro ⟨γ, δ, hγδ⟩
    have := isIso_higherShriekBaseChange_of_etale (bcE D e φ₁)
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ₁))) (bcE D e (χ.comp φ₁))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (χ.comp φ₁)))) hJ hP 2
    have H := higher_shriekGenMap_baseChange ℓ (bcE D e φ₁)
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom φ₁))) (bcE D e (χ.comp φ₁))
      (pullback.snd D.f (Spec.map (CommRingCat.ofHom (χ.comp φ₁)))) hJ hP 2 (bcJ₀ D e j₀ φ₁)
      (bcJ₀ D e j₀ (χ.comp φ₁)) j₁ (pullback.snd j₁ iW₀) hA hH ν
    rw [hF₁ 2, hF₂ 2] at H
    obtain ⟨α, β, hαβ⟩ := H
    refine ⟨α.hom ≫ γ ≫ (lamIso ℓ (Spec.map (CommRingCat.ofHom χ)) ν).hom,
      (lamIso ℓ (Spec.map (CommRingCat.ofHom χ)) ν).inv ≫ δ ≫ β.hom, ?_⟩
    simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [reassoc_of% hγδ]
    exact hαβ.symm

end WeilConjectures.Etale
end

end
