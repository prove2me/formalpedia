-- Prove2me | solution 1 for GlobalTheory.AbDual.IsDual.baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T16:47:53.215361+00:00
-- url     : https://prove2.me/submissions/342c496b-88ef-49ad-947e-194d36b5460b

import Mathlib
import Definitions.hex_15.hex_fd.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsAdditiveOfUniversal_4912411629687fdc
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Theorems.hex_12.hex_f8.Thm_GlobalTheory_AbDual_pt_ext
import Theorems.hex_88.hex_bf.Thm_GlobalTheory_AbDual_liftPt_left
import Theorems.hex_81.hex_a3.Thm_GlobalTheory_AbDual_mul_left_comp
import Theorems.hex_e8.hex_f7.Thm_GlobalTheory_AbDual_one_left_comp
import Theorems.hex_13.hex_81.Thm_GlobalTheory_AbDual_lift_left_fst
import Theorems.hex_5f.hex_ce.Thm_GlobalTheory_AbDual_lift_left_snd
import Theorems.hex_7d.hex_3e.Thm_GlobalTheory_AbDual_trR_fst
import Theorems.hex_47.hex_84.Thm_GlobalTheory_AbDual_trR_snd
import Theorems.hex_e3.hex_77.Thm_GlobalTheory_AbDual_trL_snd
import Theorems.hex_12.hex_1e.Thm_GlobalTheory_AbDual_trL_fst
import Theorems.hex_55.hex_99.Thm_GlobalTheory_AbDual_evc_eq
import Theorems.hex_37.hex_72.Thm_GlobalTheory_AbDual_evc_trR
import Theorems.hex_2f.hex_3e.Thm_GlobalTheory_AbDual_lift_trR
import Theorems.hex_ca.hex_ec.Thm_GlobalTheory_AbDual_trR_section
import Theorems.hex_ab.hex_aa.Thm_GlobalTheory_AbDual_evc_one_right
import Theorems.hex_0c.hex_83.Thm_GlobalTheory_AbDual_isAdditive_iff
import Theorems.hex_ca.hex_00.Thm_GlobalTheory_AbDual_triv_ev_iff
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_dc.hex_af.Thm_GlobalTheory_EffCartierData_pull_comp
import Theorems.hex_2d.hex_bc.Thm_GlobalTheory_EffCartierData_pull_id
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [reassoc] GlobalTheory.AbDual.lift_left_fst
attribute [reassoc] GlobalTheory.AbDual.lift_left_snd
attribute [reassoc] GlobalTheory.AbDual.trR_fst
attribute [reassoc] GlobalTheory.AbDual.trR_snd
attribute [reassoc] GlobalTheory.AbDual.trL_snd
attribute [reassoc] GlobalTheory.AbDual.trL_fst

set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AbDual
variable {S S' : Scheme.{0}} {b : S' ⟶ S}
variable {A B : Over S} [GrpObj A] [GrpObj B] {A' B' : Over S'} [GrpObj A'] [GrpObj B']
  {f : A'.left ⟶ A.left} {g : B'.left ⟶ B.left} {h : (A' ⊗ B').left ⟶ (A ⊗ B).left}
namespace GlobalTheory.AbDual
namespace IsDual
theorem _root_.solution (hf : IsGrpPullback A' A b f) (hg : IsGrpPullback B' B b g)
    (h₁ : h ≫ (fst A B).left = (fst A' B').left ≫ f) (h₂ : h ≫ (snd A B).left = (snd A' B').left ≫ g)
    {P : LB (A ⊗ B).left} {P' : LB (A' ⊗ B').left} (hP' : P'.IsLB) (e : LBIso (P.pull h) P')
    (hd : IsDual A B P) : IsDual A' B' P' := by
  refine ⟨hP', (isAdditive_iff hP').2 fun Y a a' t ↦ ?_, (triv_ev_iff hP' _ _).2 ?_, fun T M hM hA ↦ ?_⟩
  · rw [evc_eq h₁ h₂ hd.isLB hP' e (a * a') t (pushP hf (s := Y.hom) rfl a * pushP hf (s := Y.hom) rfl a') (pushP hg (s := Y.hom) rfl t)
      (mul_left_comp hf rfl rfl rfl) rfl, evc_eq h₁ h₂ hd.isLB hP' e a t (pushP hf (s := Y.hom) rfl a) (pushP hg (s := Y.hom) rfl t) rfl rfl,
      evc_eq h₁ h₂ hd.isLB hP' e a' t (pushP hf (s := Y.hom) rfl a') (pushP hg (s := Y.hom) rfl t) rfl rfl]
    exact (isAdditive_iff hd.isLB).1 hd.additive _ _ _ _
  · rw [evc_eq h₁ h₂ hd.isLB hP' e (𝟙 A') 1 (pushP hf (s := A'.hom) rfl (𝟙 A')) (1 : Over.mk (A'.hom ≫ b) ⟶ B) rfl
      (one_left_comp hg rfl)]
    exact evc_one_right hd.isLB hd.zero _
  · let T₀ : Over S := Over.mk (T.hom ≫ b)
    let k := trR hf T
    have hM₀ : (M.pull k.left).IsLB := pull_isLB hM _
    have ev₀ : ∀ (Y : Over S) (a₀ : Y ⟶ A) (t₀ : Y ⟶ T₀), evc hM₀ a₀ t₀ = evc hM
        (liftPt hf (t₀.left ≫ T.hom) a₀.left (by rw [Over.w a₀, Category.assoc]; exact (Over.w t₀).symm))
        (Over.homMk t₀.left rfl : Over.mk (t₀.left ≫ T.hom) ⟶ T) := fun Y a₀ t₀ ↦ by
      rw [evc, evc, cls_pull hM, ← pull_comp, lift_trR]
    have hadd : IsAdditive (M.pull k.left) := (isAdditive_iff hM₀).2 fun Y a₀ a₀' t₀ ↦ by
      have hs : (t₀.left ≫ T.hom) ≫ b = Y.hom := by rw [Category.assoc]; exact Over.w t₀
      have w₁ : a₀.left ≫ A.hom = (t₀.left ≫ T.hom) ≫ b := by rw [Over.w a₀]; exact hs.symm
      have w₂ : a₀'.left ≫ A.hom = (t₀.left ≫ T.hom) ≫ b := by rw [Over.w a₀']; exact hs.symm
      have w₃ : (a₀ * a₀').left ≫ A.hom = (t₀.left ≫ T.hom) ≫ b := by rw [Over.w (a₀ * a₀')]; exact hs.symm
      have hmul : liftPt hf (t₀.left ≫ T.hom) (a₀ * a₀').left w₃ =
          liftPt hf _ a₀.left w₁ * liftPt hf _ a₀'.left w₂ :=
        pt_ext hf (by
          rw [liftPt_left]
          exact (mul_left_comp hf hs (x₀ := a₀) (y₀ := a₀') (liftPt_left _ _ _ _) (liftPt_left _ _ _ _)).symm)
      rw [ev₀, ev₀, ev₀, hmul]
      exact (isAdditive_iff hM).1 hA _ _ _ _
    obtain ⟨x₀, hx₀, hu⟩ := hd.univ T₀ _ hM₀ hadd
    obtain ⟨j, hj⟩ : ∃ j : (A' ⊗ T).left ⟶ (A ⊗ T₀).left, j ≫ k.left = 𝟙 (A' ⊗ T).left :=
      ⟨_, trR_section hf T⟩
    have inj : ∀ c c' : Pic (A' ⊗ T).left, CechPic.pull k.left c = CechPic.pull k.left c' → c = c' :=
      fun c c' hc ↦ by
        have := congrArg (CechPic.pull j) hc
        rwa [← pull_comp, ← pull_comp, hj, pull_id, pull_id] at this
    have key : ∀ y : T ⟶ B', LBIso M (ev P' (fst A' T) (snd A' T ≫ y)) ↔
        LBIso (X := (A ⊗ T₀).left) (M.pull k.left) (ev P (fst A (Over.mk (T.hom ≫ b))) (snd A (Over.mk (T.hom ≫ b)) ≫ pushP hg (s := T.hom) rfl y)) := fun y ↦ by
      have c₁ : LBIso M (ev P' (fst A' T) (snd A' T ≫ y)) ↔ cls M hM = evc hP' (fst A' T) (snd A' T ≫ y) :=
        (cls_eq_iff hM (pull_isLB hP' _)).symm
      have c₂ : LBIso (X := (A ⊗ T₀).left) (M.pull k.left) (ev P (fst A (Over.mk (T.hom ≫ b))) (snd A (Over.mk (T.hom ≫ b)) ≫ pushP hg (s := T.hom) rfl y)) ↔
          CechPic.pull k.left (cls M hM) = evc hd.isLB (fst A (Over.mk (T.hom ≫ b))) (snd A (Over.mk (T.hom ≫ b)) ≫ pushP hg (s := T.hom) rfl y) :=
        (cls_eq_iff hM₀ (pull_isLB hd.isLB _)).symm
      rw [c₁, c₂, ← evc_trR hf hg h₁ h₂ hd.isLB hP' e]
      exact ⟨congrArg _, inj _ _⟩
    refine ⟨liftPt hg T.hom x₀.left (Over.w x₀), (key _).2 ?_, fun y hy ↦ ?_⟩
    · have hx : pushP hg (s := T.hom) rfl (liftPt hg T.hom x₀.left (Over.w x₀)) = x₀ :=
        Over.OverMorphism.ext (liftPt_left _ _ _ _)
      rw [hx]
      exact hx₀
    · refine pt_ext hg ?_
      rw [liftPt_left]
      exact congrArg (fun z ↦ z.left) (hu _ ((key y).1 hy))
end IsDual
end GlobalTheory.AbDual
