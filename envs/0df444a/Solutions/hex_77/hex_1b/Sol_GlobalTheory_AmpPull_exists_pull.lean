-- Prove2me | solution 1 for GlobalTheory.AmpPull.exists_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:38:56.21539+00:00
-- url     : https://prove2.me/submissions/e5f5d009-1d26-4070-a093-ed40c1264023

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_3b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AmpleDeterminantFramesPullbackOfIsAffineHom
import Theorems.hex_8a.hex_95.Thm_GlobalTheory_AmpPull_kap_fst
import Theorems.hex_c3.hex_42.Thm_GlobalTheory_AmpPull_kap_snd
import Theorems.hex_50.hex_02.Thm_GlobalTheory_AmpPull_kap_sq
import Theorems.hex_48.hex_aa.Thm_GlobalTheory_AmpPull_exists_rel_down
import Theorems.hex_22.hex_68.Thm_GlobalTheory_AmpPull_lin_down
import Theorems.hex_22.hex_87.Thm_GlobalTheory_AmpPull_basis_down
import Theorems.hex_f5.hex_24.Thm_GlobalTheory_AmpPull_res_sq
import Theorems.hex_46.hex_12.Thm_GlobalTheory_HostModel_host_d
import Theorems.hex_a4.hex_ce.Thm_GlobalTheory_HostModel_host_rt
import Theorems.hex_98.hex_4b.Thm_GlobalTheory_HostModel_host_rt0_eq_I_mul_sqrt_seven
import Theorems.hex_53.hex_92.Thm_GlobalTheory_HostModel_host_w0_eq_halfSqrtNegSeven
import Theorems.hex_f4.hex_2b.Thm_GlobalTheory_HostModel_hypDatum_p
import Theorems.hex_76.hex_c2.Thm_GlobalTheory_HostModel_hypDatum_q
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_8f.hex_7e.Thm_GlobalTheory_TorusExt_qkMk_g
import Theorems.hex_c7.hex_2c.Thm_GlobalTheory_TorusExt_qkMk_y
import Theorems.hex_f5.hex_be.Thm_GlobalTheory_UU_IsWt_inv
import Theorems.hex_74.hex_24.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineX
import Theorems.hex_0a.hex_35.Thm_GlobalTheory_WeierstrassCurve_affineMap_affineY
import Theorems.hex_98.hex_04.Thm_GlobalTheory_WeierstrassCurve_affineMap_algebraMap
import Theorems.hex_24.hex_29.Thm_GlobalTheory_WeierstrassCurve_originMap_algebraMap
import Theorems.hex_91.hex_17.Thm_GlobalTheory_WeierstrassCurve_originMap_originW
import Theorems.hex_f1.hex_d7.Thm_GlobalTheory_WeierstrassCurve_originMap_originZ
import Theorems.hex_97.hex_24.Thm_GlobalTheory_nonzeroLocus_chartSec
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_20.hex_83.Thm_ReciprocityTheory_AnForm_R_exists_chart
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_51.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocusOne
import Theorems.hex_ca.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_abLocus_pullback
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_63.hex_89.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_exists_chart
import Theorems.hex_7e.hex_dd.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_linComb
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.HostModel.host_d
attribute [local simp] GlobalTheory.HostModel.host_rt
attribute [local simp] GlobalTheory.HostModel.host_rt0_eq_I_mul_sqrt_seven
attribute [local simp] GlobalTheory.HostModel.host_w0_eq_halfSqrtNegSeven
attribute [local simp] GlobalTheory.HostModel.hypDatum_p
attribute [local simp] GlobalTheory.HostModel.hypDatum_q
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.TorusExt.qkMk_g
attribute [local simp] GlobalTheory.TorusExt.qkMk_y
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineX
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_affineY
attribute [local simp] GlobalTheory.WeierstrassCurve.affineMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_algebraMap
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originW
attribute [local simp] GlobalTheory.WeierstrassCurve.originMap_originZ
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpPull
open GlobalTheory.LN GlobalTheory.ArcPull
variable {Z Z' : Scheme.{0}} {G : Over Z} {G' : Over Z'} {L : LB G.left} {L' : LB G'.left} {f : Z' ⟶ Z}
  {φ : G'.left ⟶ G.left}
variable {w : LB.Iso L' (L.pull φ)}
namespace GlobalTheory.AmpPull
theorem _root_.solution [GrpObj G] (hG : IsSemiAbelian G) (hP : IsPullback φ G'.hom G.hom f) (hw : PGen w) (hL : L.IsLB)
    (hL' : L'.IsLB) [IsAffineHom f] {N : ℕ} (A : AmpFrames G L N) :
    ∃ A' : AmpFrames G' L' N, A'.r = A.r ∧ A'.s = A.s := by
  have le : ∀ J : PUnit → A.A.ι, (A.A.pull f).U J ≤ f ⁻¹ᵁ A.A.U (J PUnit.unit) := fun J _ hy => mem_pull.1 hy
  let e : ∀ J : PUnit → A.A.ι, (Over.mk ((A.A.pull f).U J).ι).left ⟶ (Over.mk (A.A.U (J PUnit.unit)).ι).left :=
    fun J => f.resLE _ _ (le J)
  have he : ∀ J, e J ≫ (Over.mk (A.A.U (J PUnit.unit)).ι).hom = (Over.mk ((A.A.pull f).U J).ι).hom ≫ f :=
    fun J => f.resLE_comp_ι _
  choose th hth using fun J => exists_rel_down hw hL hL' _ (kap_snd hP.w _ _ (e J) (he J)) (A.th (J PUnit.unit))
  choose b hb using fun J k => exists_rel_down hw hL hL' _ (kap_snd hP.w _ _ (e J) (he J)) (A.b (J PUnit.unit) k)
  refine ⟨⟨A.A.pull f, LB.isLB_linComb A.isLB _ _, fun z => ?_, A.n, th, b, A.r, A.s, fun J J' => ?_,
    fun J W _ _ _ hW χ hχ => ?_⟩, rfl, rfl⟩
  · obtain ⟨d, s, hd, hz, ha⟩ := A.ample (f z)
    let a := chartPullLinComb A.A f (K := Fin 1) (fun _ => 𝟙 Z') (fun _ => 𝟙 Z) (fun _ => (d : ℤ)) f
      (fun _ => by rw [Category.id_comp, Category.comp_id])
    have hl : nonzeroLocus (chartSec a s) = f ⁻¹ᵁ nonzeroLocus s := nonzeroLocus_chartSec a s fun y _ _ => by
      obtain ⟨i, hi⟩ := exists_chart A.isLB (f y)
      exact ⟨fun _ _ => i, Set.mem_iInter.2 fun _ => mem_pull.2 hi⟩
    refine ⟨d, chartSec a s, hd, ?_, ?_⟩
    · exact hl.ge hz
    · exact hl ▸ ha.preimage f
  · obtain ⟨c, M, ⟨t, t₁, t₂⟩, hk, hg⟩ := A.trans (J PUnit.unit) (J' PUnit.unit)
    have le₂ : (A.A.pull f).U J ⊓ (A.A.pull f).U J' ≤ f ⁻¹ᵁ (A.A.U (J PUnit.unit) ⊓ A.A.U (J' PUnit.unit)) :=
      fun _ hy => ⟨le J hy.1, le J' hy.2⟩
    let e₁ : (Over.mk ((A.A.pull f).U J ⊓ (A.A.pull f).U J').ι).left ⟶
        (Over.mk (A.A.U (J PUnit.unit) ⊓ A.A.U (J' PUnit.unit)).ι).left := f.resLE _ _ le₂
    have he₁ : e₁ ≫ (Over.mk (A.A.U (J PUnit.unit) ⊓ A.A.U (J' PUnit.unit)).ι).hom =
        (Over.mk ((A.A.pull f).U J ⊓ (A.A.pull f).U J').ι).hom ≫ f := f.resLE_comp_ι _
    have s₁ := kap_sq hP.w he₁ (he J) (Over.homMk (Z'.homOfLE inf_le_left) (by simp))
      (Over.homMk (Z.homOfLE inf_le_left) (by simp)) (res_sq (le J) le₂ inf_le_left inf_le_left)
    have s₂ := kap_sq hP.w he₁ (he J') (Over.homMk (Z'.homOfLE inf_le_right) (by simp))
      (Over.homMk (Z.homOfLE inf_le_right) (by simp)) (res_sq (le J') le₂ inf_le_right inf_le_right)
    have o : (fun _ : Fin 1 => e₁.appTop.hom 1) = fun _ => 1 := funext fun _ => map_one _
    refine ⟨Units.map e₁.appTop.hom.toMonoidHom c, Matrix.GeneralLinearGroup.map e₁.appTop.hom M, ?_, fun k => ?_, ?_⟩
    · obtain ⟨t', R⟩ := exists_rel_down hw hL hL' _ (kap_snd hP.w _ _ e₁ he₁) t
      exact ⟨t', o ▸ lin_down hL s₁ (kap_fst _ _ _ _ _) R (fun _ => hth J) t₁,
        lin_down hL s₂ (kap_fst _ _ _ _ _) R (fun _ => hth J') t₂⟩
    · obtain ⟨t, t₁, t₂⟩ := hk k
      obtain ⟨t', R⟩ := exists_rel_down hw hL hL' _ (kap_snd hP.w _ _ e₁ he₁) t
      exact ⟨t', o ▸ lin_down hL s₁ (kap_fst _ _ _ _ _) R (fun _ => hb J k) t₁,
        lin_down hL s₂ (kap_fst _ _ _ _ _) R (hb J') t₂⟩
    · have g₁ : ((A.A.pull f).g J J').val = (f.appLE _ _ le₂).hom (A.A.g (J PUnit.unit) (J' PUnit.unit)).val := by
        show (∏ _k : PUnit, (res le₂ (pullU f _ (A.A.g (J PUnit.unit) (J' PUnit.unit)))) ^ (1 : ℤ)).val = _
        rw [Fintype.prod_unique, zpow_one]; rfl
      have g₂ : (A.A.U (J PUnit.unit) ⊓ A.A.U (J' PUnit.unit)).topIso.inv ≫ e₁.appTop =
          f.appLE _ _ le₂ ≫ ((A.A.pull f).U J ⊓ (A.A.pull f).U J').topIso.inv := by
        show _ ≫ (f.resLE _ _ le₂).app ⊤ = _
        rw [Scheme.Hom.resLE_app_top]; exact Iso.inv_hom_id_assoc _ _
      have g₃ := congrArg (fun q => q.hom (A.A.g (J PUnit.unit) (J' PUnit.unit)).val) g₂
      rw [g₁]
      refine g₃.symm.trans ((congrArg e₁.appTop.hom hg).trans ?_)
      rw [Matrix.GeneralLinearGroup.map_det]
      exact congrArg Units.val ((map_mul (Units.map e₁.appTop.hom.toMonoidHom) _ _).trans
        (congrArg₂ (· * ·) (map_zpow _ _ _) (map_zpow _ _ _)))
  · have hab : Set.range (jK W ≫ (χ ≫ e J) ≫ (A.A.U (J PUnit.unit)).ι) ⊆ abLocus G := by
      rintro _ ⟨x, rfl⟩
      have q : jK W ≫ (χ ≫ e J) ≫ (A.A.U (J PUnit.unit)).ι = (jK W ≫ χ ≫ ((A.A.pull f).U J).ι) ≫ f := by
        simp only [Category.assoc]; exact congrArg (fun q => jK W ≫ χ ≫ q) (he J)
      rw [q]
      exact (abLocus_pullback abLocusOne hG hP _).2 (hχ ⟨x, rfl⟩)
    obtain ⟨B₁, B₂⟩ := A.trait (J PUnit.unit) W hW (χ ≫ e J) hab
    exact ⟨basis_down hP hw hL hL' (he J) χ (fun _ => hth J) B₁, basis_down hP hw hL hL' (he J) χ (hb J) B₂⟩
end GlobalTheory.AmpPull
