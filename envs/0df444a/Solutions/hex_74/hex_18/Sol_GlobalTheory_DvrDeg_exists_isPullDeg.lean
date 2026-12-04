-- Prove2me | solution 1 for GlobalTheory.DvrDeg.exists_isPullDeg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:21:19.979957+00:00
-- url     : https://prove2.me/submissions/374ec011-5a02-4537-858e-4c674776c2f5

import Mathlib
import Definitions.hex_7a.hex_09.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ModelsAt
import Definitions.hex_36.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsDegenerationPreDataOverSubfield
import Definitions.hex_d6.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsDegenerationDataExtensionOverDvr
import Theorems.hex_6b.hex_5d.Thm_GlobalTheory_DvrDeg_nonempty_psiOn_generic
import Theorems.hex_52.hex_1c.Thm_GlobalTheory_DvrDeg_exists_isPullDeg_of_val
import Theorems.hex_da.hex_60.Thm_GlobalTheory_DvrDeg_isOpenImmersion_generic
import Theorems.hex_fa.hex_fe.Thm_GlobalTheory_DvrDeg_exists_fracInv
import Theorems.hex_c4.hex_e3.Thm_GlobalTheory_DvrDeg_exists_points
import Theorems.hex_b8.hex_a7.Thm_GlobalTheory_ArcPull_fracMap_sq
import Theorems.hex_91.hex_c3.Thm_GlobalTheory_ArcQ_ThMul_refl
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3f.hex_35.Thm_GlobalTheory_Cartier_IsRegularFn_mem
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_d5.hex_19.Thm_GlobalTheory_FieldPull_exists_isPullDeg_of_val
import Theorems.hex_b2.hex_b2.Thm_GlobalTheory_Forms_coe_levelEquiv
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_b3.hex_13.Thm_GlobalTheory_PrincipalDatum_act_tmul
import Theorems.hex_ce.hex_c2.Thm_GlobalTheory_SelfUnif_exists_sym
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_da.hex_ba.Thm_GlobalTheory_SqZero_ptsMap_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_d7.hex_85.Thm_GlobalTheory_TripleMap_exists_rigidified
import Theorems.hex_fe.hex_f5.Thm_GlobalTheory_UnifCompare_injective
import Theorems.hex_8f.hex_63.Thm_GlobalTheory_coe_modNEquivTorsion_mk
import Theorems.hex_f3.hex_80.Thm_GlobalTheory_coe_symplecticGroupMap
import Theorems.hex_52.hex_f0.Thm_GlobalTheory_orthogonalQuotientForm_mk
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_64.hex_b9.Thm_P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a
import Theorems.hex_90.hex_17.Thm_ReciprocityTheory_ChartRestriction_G_Chart_spMap_comp
import Theorems.hex_b1.hex_e6.Thm_ReciprocityTheory_ChartRestriction_G_DVR_pullGen_isGen
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_ef.hex_91.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gen
import Theorems.hex_8d.hex_85.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_up
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_16.hex_16.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_spMap_comp
import Theorems.hex_23.hex_8e.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_val_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul
attribute [local simp] GlobalTheory.Forms.coe_levelEquiv
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.PrincipalDatum.act_tmul
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.SqZero.ptsMap_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.coe_modNEquivTorsion_mk
attribute [local simp] GlobalTheory.coe_symplecticGroupMap
attribute [local simp] GlobalTheory.orthogonalQuotientForm_mk
attribute [local simp] GlobalTheory.restrictPoints_val
attribute [local simp] P2M_GlobalTheory_GtAn__y_apply_0bf7c0e9446a



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.DvrDeg
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.ArcPull GlobalTheory.PsiEvenPull
attribute [local instance] Over.cartesianMonoidalCategory
variable (V K : Type) [CommRing V] [IsDomain V] [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
variable {V K}
namespace GlobalTheory.DvrDeg
theorem _root_.solution (hC : CubeSt) (P : PolAV (Sp V)) (D : DegPre K) (Φ : D.P.A.left ⟶ P.A.left)
    (gp : IsGrpPullback D.P.A P.A (spMap (algebraMap V K)) Φ) (hw₀ : LBIso D.P.L (P.L.pull Φ)) :
    ∃ (D₀ : DegPre V) (hD : IsPullDeg (algebraMap V K) D₀ D), D₀.P = P ∧ HEq (proj hD) Φ := by
  obtain ⟨w₀, hw₀⟩ := hw₀
  have hi := IsFractionRing.injective V K
  have := P.isAb.proper
  have := isOpenImmersion_generic V
  obtain ⟨c₀, cadd, hc⟩ := exists_points gp D.c D.c_add
  obtain ⟨rig, hrig⟩ := P.rigid
  obtain ⟨cub⟩ := (hC _ P ⟨P.L, rig, P.isLB, hrig⟩ rfl).1
  obtain ⟨sym, hsym, hsr⟩ := SelfUnif.exists_sym P
  obtain ⟨w, hw, hr⟩ := TripleMap.exists_rigidified P.isLB D.P.isLB w₀ ((isGen_iff w₀).1 hw₀) (eSec P.A)
    (eSec D.P.A) D.P.A.hom (Over.w η[D.P.A]) (spMap (algebraMap V K)) (cubeMapOf gp).e_comm rig hrig D.rig D.rig_gen
  obtain ⟨σ, h₁, h₂⟩ := exists_fracInv V K
  let s : (TK V).left ⟶ (TK K).left := spMap σ
  have s₁ : genMap hi ≫ s = 𝟙 _ :=
    (spMap_comp _ _).symm.trans ((congrArg spMap h₁).trans (Spec.map_id (CommRingCat.of (FractionRing K))))
  have s₂ : s ≫ genMap hi = 𝟙 _ :=
    (spMap_comp _ _).symm.trans ((congrArg spMap h₂).trans (Spec.map_id (CommRingCat.of (FractionRing V))))
  have hx : ∀ χ, D.xK χ ≫ Φ = genMap hi ≫ ptK (c₀ χ) := fun χ => by
    show (jK K ≫ (D.c χ).left) ≫ Φ = genMap hi ≫ jK V ≫ (c₀ χ).left
    rw [Category.assoc, hc, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ _) ((Category.id_comp _).symm.trans (fracMap_sq hi))
  choose t ht vt using fun χ : D.X => exists_up hw P.isLB D.P.isLB (D.psi χ) (D.psi_gen χ)
  choose psi hpsi vpsi using fun χ : D.X => exists_gen P.isLB (K' := PUnit)
    (φ' := fun _ => ptK (c₀ χ)) (ε' := fun _ => -1)
    (fun U _ h => Finset.prod_congr rfl fun _ _ => congrArg (fun q => h q ^ (-1 : ℤ)) (by
      show s ≫ D.xK χ ≫ Φ = _
      rw [hx, ← Category.assoc, s₂, Category.id_comp]))
    (LB.pullGen P.L _ _ (t χ) s) (DVR.pullGen_isGen _ _ _ _ (ht χ) s)
  let D₀ : DegPre V :=
    { P := P, rig := rig, rig_gen := hrig, cub := cub, sym := sym, sym_gen := hsym, sym_rig := hsr, X := D.X,
      c := c₀, c_add := cadd, psi := psi, psi_gen := hpsi }
  obtain ⟨ψW⟩ := nonempty_psiOn_generic D₀
  obtain ⟨hD, e⟩ := exists_isPullDeg_of_val hi D₀ D ψW (jK V).isoOpensRange.hom (jK V).isoOpensRange_hom_ι gp w hw hr
    (AddEquiv.refl _) hc (fun x z J J' hJ hJ' => by
      have v := vt x _ (𝟙 _) z _ _ (hJ.mem _ (𝟙 _)) (hJ'.mem _ (𝟙 _))
      refine (vpsi x _ _ z J hJ).trans ((val_pull hJ _ _ _).trans
        ((congrArg (fun r => val (t x) r z J) s₁).trans (v.trans (congrArg₂ (· * ·) ?_ rfl))))
      rw [pw, Fintype.prod_unique, zpow_neg_one]
      simp only [om, Category.id_comp])
  exact ⟨D₀, hD, rfl, heq_of_eq e⟩
end GlobalTheory.DvrDeg
