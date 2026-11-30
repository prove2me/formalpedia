-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ggeo.LocalLift.exists_extension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:38:41.862641+00:00
-- url     : https://prove2.me/submissions/db624ba2-e193-41f4-a25f-7e4635a0102d

import Mathlib
import Definitions.hex_27.hex_d2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SectionExtendsFromStalkPullback
import Theorems.hex_dd.hex_6f.Thm_GlobalTheory_CompanionTheory_Ggeo_LocalLift_exists_mul_eq_of_isPushout
import Theorems.hex_83.hex_47.Thm_GlobalTheory_CompanionTheory_Ggeo_LocalLift_stalk_exists_mul_eq
import Theorems.hex_d9.hex_3a.Thm_GlobalTheory_CompanionTheory_Ggeo_LocalLift_fromSpecStalk_appLE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ggeo GlobalTheory.CompanionTheory.Ggeo.LocalLift
namespace GlobalTheory.CompanionTheory.Ggeo.LocalLift
theorem _root_.solution {X Y Z P : Scheme.{0}} (π : Y ⟶ X) (p : X) (y₀ : Y) (hy : π y₀ = p)
    (fst : P ⟶ Y) (snd : P ⟶ Spec (X.presheaf.stalk p))
    (H : IsPullback fst snd π (X.fromSpecStalk p)) (c : Z ⟶ P) [IsClosedImmersion c]
    (s : Γ(Z, ⊤)) :
    ∃ (W : Y.Opens) (f : Γ(Y, W)), y₀ ∈ W ∧ ((c ≫ fst).app W).hom f =
      Z.presheaf.map (homOfLE (le_top : (c ≫ fst) ⁻¹ᵁ W ≤ ⊤)).op s := by
  obtain ⟨V, hV, hpV, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := p) (by simp)
  have hy₀ : y₀ ∈ π ⁻¹ᵁ V := (Scheme.Hom.mem_preimage π).2 (by rw [hy]; exact hpV)
  obtain ⟨W₀, hW₀, hy₀W₀, hW₀V⟩ := exists_isAffineOpen_mem_and_subset hy₀
  have hUSX : W₀ ≤ π ⁻¹ᵁ V := fun x hx => hW₀V hx
  have hUST : (⊤ : (Spec (X.presheaf.stalk p)).Opens) ≤ X.fromSpecStalk p ⁻¹ᵁ V := by
    intro x _
    have hx : X.fromSpecStalk p x ∈ Set.range (X.fromSpecStalk p) := ⟨x, rfl⟩
    rw [Scheme.range_fromSpecStalk] at hx
    have hx' : X.fromSpecStalk p x ⤳ p := hx
    exact (Scheme.Hom.mem_preimage _).2 (Specializes.mem_open hx' V.isOpen hpV)
  obtain ⟨UY, hUY⟩ : ∃ UY, UY = fst ⁻¹ᵁ W₀ ⊓ snd ⁻¹ᵁ ⊤ := ⟨_, rfl⟩
  have hUYle : UY ≤ fst ⁻¹ᵁ W₀ := by
    rw [hUY]
    exact inf_le_left
  have hpo := (isIso_pushoutSection_iff H hUST hUSX hUY).1
    (isIso_pushoutSection_of_isAffineOpen H hUST hUSX hUY hV (isAffineOpen_top _) hW₀)
  have hUYaff : IsAffineOpen UY := by
    have hpb := Scheme.Hom.isPullback_resLE H hUST hUSX hUY
    haveI : IsAffine (W₀ : Scheme.{0}) := hW₀
    haveI : IsAffine (V : Scheme.{0}) := hV
    haveI : IsAffine ((⊤ : (Spec (X.presheaf.stalk p)).Opens) : Scheme.{0}) :=
      isAffineOpen_top _
    haveI := Scheme.Pullback.isAffine_of_isAffine_isAffine_isAffine
      (π.resLE V W₀ hUSX) ((X.fromSpecStalk p).resLE V ⊤ hUST)
    exact IsAffine.of_isIso hpb.isoPullback.hom
  obtain ⟨d, GlobalTheory.CompanionTheory.RedCov.Levi.hd⟩ := Scheme.Hom.app_surjective c UY hUYaff
    ((Z.presheaf.map (homOfLE (le_top : c ⁻¹ᵁ UY ≤ ⊤)).op).hom s)
  have hd' : (c.app UY).hom d = (Z.presheaf.map (homOfLE (le_top : c ⁻¹ᵁ UY ≤ ⊤)).op).hom s :=
    GlobalTheory.CompanionTheory.RedCov.Levi.hd
  have hg : ∀ c' : Γ(Spec (X.presheaf.stalk p), ⊤), ∃ a, ∃ m ∈
      (IsUnit.submonoid (X.presheaf.stalk p)).comap (X.presheaf.germ V p hpV).hom,
      c' * ((X.fromSpecStalk p).appLE V ⊤ hUST).hom m =
        ((X.fromSpecStalk p).appLE V ⊤ hUST).hom a := by
    intro c'
    obtain ⟨a, m, hmu, hm⟩ := GlobalTheory.CompanionTheory.Ggeo.LocalLift.stalk_exists_mul_eq hV hpV
      ((Scheme.ΓSpecIso (X.presheaf.stalk p)).hom.hom c')
    refine ⟨a, m, Submonoid.mem_comap.2 ((IsUnit.mem_submonoid_iff _).2 hmu), ?_⟩
    rw [GlobalTheory.CompanionTheory.Ggeo.LocalLift.fromSpecStalk_appLE hpV, CommRingCat.hom_comp, RingHom.comp_apply, RingHom.comp_apply,
      ← hm, map_mul]
    exact congrArg (fun t => t * _) (CommRingCat.inv_hom_apply _ c').symm
  obtain ⟨m, hmM, b, hb⟩ := GlobalTheory.CompanionTheory.Ggeo.LocalLift.exists_mul_eq_of_isPushout hpo _ hg d
  have hmu : IsUnit ((X.presheaf.germ V p hpV).hom m) :=
    (IsUnit.mem_submonoid_iff _).1 (Submonoid.mem_comap.1 hmM)
  have hy₀W : y₀ ∈ Y.basicOpen ((π.appLE V W₀ hUSX).hom m) := by
    rw [Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply, Scheme.basicOpen_res]
    refine TopologicalSpace.Opens.mem_inf.2 ⟨hy₀W₀, ?_⟩
    rw [← Scheme.preimage_basicOpen, Scheme.Hom.mem_preimage, hy]
    exact (X.mem_basicOpen m p hpV).2 hmu
  obtain ⟨fm, hfm⟩ : ∃ fm, (π.appLE V W₀ hUSX).hom m = fm := ⟨_, rfl⟩
  rw [hfm] at hb hy₀W
  have hWW₀ : Y.basicOpen fm ≤ W₀ := Y.basicOpen_le fm
  have hu : IsUnit ((Y.presheaf.map (homOfLE hWW₀).op).hom fm) :=
    RingedSpace.isUnit_res_basicOpen _ fm
  refine ⟨Y.basicOpen fm, (Y.presheaf.map (homOfLE hWW₀).op).hom b * ↑hu.unit⁻¹, hy₀W, ?_⟩
  have hQ : (c ≫ fst) ⁻¹ᵁ Y.basicOpen fm ≤ c ⁻¹ᵁ UY := by
    rw [hUY]
    intro z hz
    exact (Scheme.Hom.mem_preimage c).2 (TopologicalSpace.Opens.mem_inf.2
      ⟨(Scheme.Hom.mem_preimage fst).2 (hWW₀ ((Scheme.Hom.mem_preimage (c ≫ fst)).1 hz)),
        (Scheme.Hom.mem_preimage snd).2 (by simp)⟩)
  have E₁ : Y.presheaf.map (homOfLE hWW₀).op ≫ (c ≫ fst).app (Y.basicOpen fm) =
      fst.appLE W₀ UY hUYle ≫ c.appLE UY ((c ≫ fst) ⁻¹ᵁ Y.basicOpen fm) hQ := by
    rw [Scheme.Hom.app_eq_appLE, Scheme.Hom.map_appLE, Scheme.Hom.appLE_comp_appLE]
  have e₁ : ∀ x, ((c ≫ fst).app (Y.basicOpen fm)).hom
      ((Y.presheaf.map (homOfLE hWW₀).op).hom x) =
      (c.appLE UY ((c ≫ fst) ⁻¹ᵁ Y.basicOpen fm) hQ).hom ((fst.appLE W₀ UY hUYle).hom x) := by
    intro x
    have := congrArg (fun φ => CommRingCat.Hom.hom φ x) E₁
    simpa only [CommRingCat.hom_comp, RingHom.comp_apply] using this
  have E₂ : Z.presheaf.map (homOfLE (le_top : c ⁻¹ᵁ UY ≤ ⊤)).op ≫
      Z.presheaf.map (homOfLE hQ).op =
      Z.presheaf.map (homOfLE (le_top : (c ≫ fst) ⁻¹ᵁ Y.basicOpen fm ≤ ⊤)).op := by
    (rw [← Functor.map_comp]) <;> rfl
  have e₂ : (c.appLE UY ((c ≫ fst) ⁻¹ᵁ Y.basicOpen fm) hQ).hom d =
      (Z.presheaf.map (homOfLE (le_top : (c ≫ fst) ⁻¹ᵁ Y.basicOpen fm ≤ ⊤)).op).hom s := by
    have h₂ := congrArg (fun φ => CommRingCat.Hom.hom φ s) E₂
    simp only [CommRingCat.hom_comp, RingHom.comp_apply] at h₂
    rw [← h₂, ← hd', Scheme.Hom.appLE, CommRingCat.hom_comp, RingHom.comp_apply]
  rw [map_mul, e₁ b, ← hb, map_mul, e₂, ← e₁ fm, mul_assoc, ← map_mul, hu.mul_val_inv,
    map_one, mul_one]
end GlobalTheory.CompanionTheory.Ggeo.LocalLift
