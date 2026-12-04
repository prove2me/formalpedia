-- Prove2me | solution 1 for GlobalTheory.PowerPullback.backward
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:46:11.551581+00:00
-- url     : https://prove2.me/submissions/49b52c30-c718-4fc0-aab4-88dbf0627abf

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_af.hex_70.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LineBundleIsoLinCombSymmBiadditiveSubstitution
import Definitions.hex_28.hex_50.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_BiadditiveOfTrivAxes
import Definitions.hex_d0.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_SiegelPullbackIffEighthPowerPullback
import Theorems.hex_c6.hex_67.Thm_GlobalTheory_PowerPullback_biadd_eq_zero
import Theorems.hex_31.hex_22.Thm_GlobalTheory_PowerPullback_lift_square
import Theorems.hex_0d.hex_18.Thm_GlobalTheory_PowerPullback_exists_factor
import Theorems.hex_44.hex_70.Thm_GlobalTheory_PowerPullback_pair_mul
import Theorems.hex_5f.hex_81.Thm_GlobalTheory_PowerPullback_pair_symm
import Theorems.hex_3a.hex_bb.Thm_GlobalTheory_PowerPullback_prod_single
import Theorems.hex_71.hex_b8.Thm_GlobalTheory_AbLaw_CechOne_kerEquiv_val
import Theorems.hex_1f.hex_29.Thm_GlobalTheory_AbLaw_SecOnR_baseChangeEquiv_tmul
import Theorems.hex_90.hex_7a.Thm_GlobalTheory_AbLaw_cechLBBaseChangeIso_hom
import Theorems.hex_7f.hex_2a.Thm_GlobalTheory_CechPic_cls_linComb
import Theorems.hex_a1.hex_97.Thm_GlobalTheory_CechPic_cls_pull
import Theorems.hex_69.hex_74.Thm_GlobalTheory_CechPic_pull_comp
import Theorems.hex_01.hex_b8.Thm_GlobalTheory_CechPic_pull_id
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_f8.hex_c6.Thm_GlobalTheory_KuennethOne_appLE_rs
import Theorems.hex_1e.hex_6f.Thm_GlobalTheory_KuennethOne_rs_appLE
import Theorems.hex_58.hex_09.Thm_GlobalTheory_KuennethOne_rs_rs
import Theorems.hex_d5.hex_c5.Thm_GlobalTheory_KuennethOne_rs_self
import Theorems.hex_a6.hex_ec.Thm_GlobalTheory_LB_pullbackIso_hom
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AbLaw.CechOne.kerEquiv_val
attribute [local simp] GlobalTheory.AbLaw.SecOnR.baseChangeEquiv_tmul
attribute [local simp] GlobalTheory.AbLaw.cechLBBaseChangeIso_hom
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.KuennethOne.appLE_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_appLE
attribute [local simp] GlobalTheory.KuennethOne.rs_rs
attribute [local simp] GlobalTheory.KuennethOne.rs_self
attribute [local simp] GlobalTheory.LB.pullbackIso_hom
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id


section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
namespace GlobalTheory.PowerPullback
section
variable {S : Scheme.{0}} {A C : Over S} {I : Type} {pr : I → (A ⟶ C)}
  (hU : ∀ (T : Over S) (y : I → (T ⟶ C)), ∃! x : T ⟶ A, ∀ u, x ≫ pr u = y u)
include hU
end
private theorem exists_monoidHom_points_of_isGrpPullback {S S' : Scheme.{0}} {G' : Over S'} {G : Over S} [GrpObj G'] [GrpObj G] {f : S' ⟶ S}
    {φ : G'.left ⟶ G.left} (hφ : IsGrpPullback G' G f φ) (T : Over S') :
    ∃ M : (T ⟶ G') →* (Over.mk (T.hom ≫ f) ⟶ G), ∀ x, (M x).left = x.left ≫ φ := by
  refine ⟨MonoidHom.mk' (fun x => (Over.homMk (x.left ≫ φ)
    (by rw [Category.assoc, hφ.1.w, ← Category.assoc, Over.w]; rfl) : Over.mk (T.hom ≫ f) ⟶ G))
    (fun x y => ?_), fun x => rfl⟩
  apply Over.OverMorphism.ext
  exact (hφ.2 T x y _ _ rfl rfl).symm
end GlobalTheory.PowerPullback
end
end

set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.PowerPullback
open GlobalTheory.CechPic
namespace GlobalTheory.PowerPullback
theorem _root_.solution (hG : Out.GlobalFnsSt) {h g : ℕ} {W : Matrix (Fin 8) (Fin 8) ℤ} {J : Type}
    {a : J → Matrix (Fin 8) (Fin 8) ℤ}
    {bas : (Fin (2 * g) → ℤ) ≃ₗ[ℤ] (Fin 8 → (Fin h ⊕ Fin h → ℤ))} (hW : IsE8 W) {k : ℕ} {o : Type} [CommRing o]
    {b : TBase o k}
    {S S' : Scheme.{0}} {s : S ⟶ Sp o} {s' : S' ⟶ Sp o} {c : SiegPre h k (b.ζ : o) s} {c' : SiegPre h k (b.ζ : o) s'}
    {t : TObj g k J b s} {t' : TObj g k J b s'} {f : S' ⟶ S} (hc : c.Principal) (hc' : c'.Principal)
    (H : IsSharp W a bas t c) (H' : IsSharp W a bas t' c') (he : ∀ u v, ∃ j, a j = Matrix.single u v 1)
    (hT : TMap t' t f) : SiegPB c' c f := by
  obtain ⟨pr, hpr, hU, hL, hact, hpt⟩ := H
  obtain ⟨pr', hpr', hU', hL', hact', hpt'⟩ := H'
  obtain ⟨Φ, hΦ, hLΦ, hptΦ, hactΦ⟩ := hT
  have : ∀ u, IsMonHom (pr u) := hpr
  have : ∀ u, IsMonHom (pr' u) := hpr'
  choose j hj using he
  have hp : ∀ u, t.act (j 0 u) ≫ pr 0 = pr u := fun u => by
    rw [hact, hj, prod_single, if_pos rfl]
  have hp' : ∀ u w, t'.act (j 0 u) ≫ pr' w = if w = 0 then pr' u else 1 := fun u w => by
    rw [hact', hj, prod_single]
  obtain ⟨ψ, hψ, hψpr⟩ := exists_factor (0 : Fin 8) hU hU' hΦ (fun u => t.act (j 0 u))
    (fun u => t'.act (j 0 u)) hp hp' (fun u => hactΦ (j 0 u))
  let q₁ : Over.mk ((c'.A ⊗ c'.A).hom ≫ f) ⟶ c.A := Over.homMk ((fst c'.A c'.A).left ≫ ψ)
    (by rw [Category.assoc, hψ.1.w, ← Category.assoc, Over.w]; rfl)
  let q₂ : Over.mk ((c'.A ⊗ c'.A).hom ≫ f) ⟶ c.A := Over.homMk ((snd c'.A c'.A).left ≫ ψ)
    (by rw [Category.assoc, hψ.1.w, ← Category.assoc, Over.w]; rfl)
  obtain ⟨φ₂, hφ₂⟩ : ∃ φ₂ : (G2 c'.A).left ⟶ (G2 c.A).left, φ₂ = (lift q₁ q₂).left := ⟨_, rfl⟩
  have hsq : IsSquare ψ φ₂ :=
    ⟨by rw [hφ₂, ← Over.comp_left, lift_fst] <;> rfl, by rw [hφ₂, ← Over.comp_left, lift_snd] <;> rfl⟩
  refine ⟨ψ, φ₂, hψ, hsq, ?_, ?_⟩
  · have hD0 : ∑ uv : Fin 8 × Fin 8, W uv.1 uv.2 • pull (lift (pr' uv.1) (pr' uv.2)).left
        (cls c'.P c'.isLB - pull φ₂ (cls c.P c.isLB)) = 0 := by
      have hLt' := (cls_eq_iff t'.isLB (LB.isLB_linComb c'.isLB _ _)).2 hL'
      have hLt := (cls_eq_iff t.isLB (LB.isLB_linComb c.isLB _ _)).2 hL
      have hT2 := (cls_eq_iff t'.isLB (pull_isLB t.isLB Φ)).2 hLΦ
      rw [cls_pull t.isLB, hLt', hLt, cls_linComb c'.isLB, cls_linComb c.isLB, map_sum] at hT2
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at hT2
      rw [← hT2]
      refine Finset.sum_congr rfl fun uv _ => ?_
      rw [map_sub, smul_sub, map_zsmul, ← pull_comp, ← pull_comp,
        lift_square hsq Φ (hψpr uv.1) (hψpr uv.2)]
    obtain ⟨Mh, hMh⟩ := exists_monoidHom_points_of_isGrpPullback hψ (c'.A ⊗ c'.A)
    have kT : ∀ x y : c'.A ⊗ c'.A ⟶ c'.A, pull (lift x y).left (pull φ₂ (cls c.P c.isLB)) =
        pull (lift (Mh x) (Mh y)).left (cls c.P c.isLB) := fun x y => by
      rw [← pull_comp, lift_square hsq (T := Over.mk ((c'.A ⊗ c'.A).hom ≫ f)) (𝟙 _) (x := Mh x) (y := Mh y)
        (by rw [hMh, Category.id_comp]) (by rw [hMh, Category.id_comp]), Category.id_comp]
    have h0 := biadd_eq_zero (G := c'.A ⊗ c'.A ⟶ c'.A) (M := Pic (G2 c'.A).left)
      (fun x y => pull (lift x y).left (cls c'.P c'.isLB - pull φ₂ (cls c.P c.isLB)))
      (fun x x' y => by
        simp only [map_sub, kT, map_mul]
        rw [pair_mul hG c' hc' x x' y, pair_mul hG c hc (Mh x) (Mh x') (Mh y)]
        exact add_sub_add_comm _ _ _ _)
      (fun x y => by
        simp only [map_sub, kT]
        rw [pair_symm c' x y, pair_symm c (Mh x) (Mh y)])
      (n := 7) W hW.2 (fun xs => ?_) (fst c'.A c'.A) (snd c'.A c'.A)
    · simp only [lift_fst_snd, Over.id_left, pull_id] at h0
      have e := sub_eq_zero.1 h0
      exact (cls_eq_iff c'.isLB (pull_isLB c.isLB _)).1 (e.trans (cls_pull c.isLB _ _).symm)
    · obtain ⟨X, hX, -⟩ := hU' (c'.A ⊗ c'.A) xs
      have e : ∀ uv : Fin 8 × Fin 8, W uv.1 uv.2 • pull (lift (xs uv.1) (xs uv.2)).left
          (cls c'.P c'.isLB - pull φ₂ (cls c.P c.isLB)) =
          pull X.left (W uv.1 uv.2 • pull (lift (pr' uv.1) (pr' uv.2)).left
          (cls c'.P c'.isLB - pull φ₂ (cls c.P c.isLB))) := fun uv => by
        rw [map_zsmul, ← pull_comp, ← Over.comp_left, comp_lift, hX, hX]
      simp only [e]
      rw [← map_sum, hD0, map_zero]
  · obtain ⟨Mh, hMh⟩ := exists_monoidHom_points_of_isGrpPullback hψ (𝟙_ (Over S'))
    let F : Over.mk ((𝟙_ (Over S')).hom ≫ f) ⟶ 𝟙_ (Over S) :=
      Over.homMk f (by show f ≫ 𝟙 S = 𝟙 S' ≫ f; simp)
    let E₁ : (Fin h ⊕ Fin h → ℤ) →+ Additive (Over.mk ((𝟙_ (Over S')).hom ≫ f) ⟶ c.A) :=
      AddMonoidHom.mk' (fun a => Additive.ofMul (Mh (c'.lev a))) (fun a b => by
        rw [c'.lev_add, map_mul, ofMul_mul])
    let E₂ : (Fin h ⊕ Fin h → ℤ) →+ Additive (Over.mk ((𝟙_ (Over S')).hom ≫ f) ⟶ c.A) :=
      AddMonoidHom.mk' (fun a => Additive.ofMul (F ≫ c.lev a)) (fun a b => by
        rw [c.lev_add, MonObj.comp_mul, ofMul_mul])
    have hbasis : ∀ i u, E₁ (bas (Pi.single i 1) u) = E₂ (bas (Pi.single i 1) u) := fun i u => by
      show Additive.ofMul (Mh (c'.lev (bas (Pi.single i 1) u))) = Additive.ofMul (F ≫ c.lev (bas (Pi.single i 1) u))
      congr 1
      apply Over.OverMorphism.ext
      rw [hMh, Over.comp_left, ← hpt' i u, Over.comp_left, Category.assoc, hψpr u, ← Category.assoc, hptΦ i,
        Category.assoc, ← Over.comp_left, hpt i u]
      all_goals rfl
    have hE : E₁ = E₂ := by
      refine AddMonoidHom.ext fun a => ?_
      obtain ⟨v, hv0⟩ : ∃ v, v = bas.symm (Pi.single 0 a) := ⟨_, rfl⟩
      have hv : v = ∑ i, v i • (Pi.single i 1 : Fin (2 * g) → ℤ) := by
        ext m
        simp [Finset.sum_apply, Pi.single_apply]
      have ha : a = ∑ i, v i • bas (Pi.single i 1) 0 := by
        have e1 : bas v = Pi.single 0 a := by rw [hv0]; exact bas.apply_symm_apply _
        have e2 := congrFun e1 0
        rw [Pi.single_eq_same] at e2
        rw [← e2]
        conv_lhs => rw [hv]
        rw [map_sum, Finset.sum_apply]
        simp only [map_zsmul, Pi.smul_apply]
      rw [ha, map_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_zsmul, map_zsmul, hbasis]
    intro a
    have h3 : Mh (c'.lev a) = F ≫ c.lev a := congrArg Additive.toMul (DFunLike.congr_fun hE a)
    have h4 : (Mh (c'.lev a)).left = (F ≫ c.lev a).left := by rw [h3]
    rw [hMh, Over.comp_left] at h4
    exact h4
end GlobalTheory.PowerPullback
