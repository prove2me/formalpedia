-- Prove2me | solution 1 for GlobalTheory.TripleDescent.cubeCls_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T23:00:14.966596+00:00
-- url     : https://prove2.me/submissions/89e3092a-8c6f-451d-bbe8-7ac6ca5a22ce

import Mathlib
import Definitions.hex_bc.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_IsGaloisCover
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_30.hex_c8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbelianSchemeGerms
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_6a.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsPrimitiveNormalisation
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_f5.hex_83.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsLinearisation
import Definitions.hex_ed.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqOneOfSurjectiveAppTopOfSection
import Definitions.hex_eb.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsQProjOverCompOfIsFiniteNoetherianBase
import Definitions.hex_b8.hex_27.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_GaloisCoverDescentAndCartesianSquares
import Definitions.hex_5d.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDescentLinearisedLineBundleGaloisCoverStatement
import Definitions.hex_16.hex_29.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenOfRigidifiedFaithfullyFlatDescentStatement
import Definitions.hex_88.hex_61.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsProperAndExistsIsAmpleLB
import Definitions.hex_17.hex_91.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeDescendsGaloisCoverStatement
import Definitions.hex_5c.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleKTrivOfFiniteEtaleCover
import Definitions.hex_b0.hex_09.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsAbelianTripleDescentGaloisCover
import Theorems.hex_aa.hex_55.Thm_GlobalTheory_TripleDescent_exists_liftPt
import Theorems.hex_ca.hex_91.Thm_GlobalTheory_TripleDescent_pushPt_comp
import Theorems.hex_4d.hex_f8.Thm_GlobalTheory_TripleDescent_cls_cube
import Theorems.hex_ad.hex_b4.Thm_GlobalTheory_TripleDescent_pull_cubeCls
import Theorems.hex_ec.hex_7a.Thm_GlobalTheory_TripleDescent_pull_cubeCls_pre
import Theorems.hex_20.hex_26.Thm_GlobalTheory_TripleDescent_eq_zero_of_pull
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_5e.hex_69.Thm_GlobalTheory_Descent_freeIso_hom
import Theorems.hex_da.hex_b3.Thm_GlobalTheory_FreeQuotient_coe_toInvariantsTensor
import Theorems.hex_64.hex_27.Thm_GlobalTheory_GrSum_map_of
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_d7.hex_e1.Thm_GlobalTheory_ProjSpace_gradedMap_apply
import Theorems.hex_a0.hex_d7.Thm_GlobalTheory_QCoh_Qcqs_appLinearBase_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_29.hex_73.Thm_GlobalTheory_UU_mem_kSubgroup
import Theorems.hex_1a.hex_63.Thm_GlobalTheory_Wick_dividedContraction_one
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
import Theorems.hex_90.hex_70.Thm_GlobalTheory_restrictPoints_val
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_38.hex_83.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_AbelianSchemeGerms_isAbelianScheme_tensor
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Descent.freeIso_hom
attribute [local simp] GlobalTheory.FreeQuotient.coe_toInvariantsTensor
attribute [local simp] GlobalTheory.GrSum.map_of
attribute [local simp] GlobalTheory.ProjSpace.gradedMap_apply
attribute [local simp] GlobalTheory.QCoh.Qcqs.appLinearBase_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.UU.mem_kSubgroup
attribute [local simp] GlobalTheory.Wick.dividedContraction_one
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow
attribute [local simp] GlobalTheory.restrictPoints_val



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.TripleDescent
open GlobalTheory.CechPic
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} (hG : Out.GlobalFnsSt) {X Y : Scheme.{0}}
  {π : X ⟶ Y} [Flat π] [Surjective π] [QuasiCompact π] (t : SAB H X) {A : Over Y} [GrpObj A] [IsCommMonObj A]
  (hA : IsAbelianScheme A) {φ : t.G.left ⟶ A.left} (gp : IsGrpPullback t.G A π φ) (c : Pic A.left)
  (hc : pull φ c = cls t.PP.L t.PP.isLB)
include hG hA gp hc
namespace GlobalTheory.TripleDescent
theorem _root_.solution (act : OAct (𝓞 E) A) (hact : ∀ x, (t.act.act x).left ≫ φ = φ ≫ (act.act x).left) (a : 𝓞 E) :
    cubeCls ![fst A A ≫ act.act a, snd A A] c = cubeCls ![fst A A, snd A A ≫ act.act (H.bar a)] c := by
  have hA₂ := AbelianSchemeGerms.isAbelianScheme_tensor _ _ hA hA
  have := act.hom a
  have := act.hom (H.bar a)
  refine sub_eq_zero.1 (eq_zero_of_pull hG π hA₂ _ ?_ ?_)
  · rw [map_sub, pull_cubeCls_pre, pull_cubeCls_pre, sub_eq_zero]
    have e₁ : η[A ⊗ A] ≫ fst A A = 1 := by simp [Hom.one_def]
    have e₂ : η[A ⊗ A] ≫ snd A A = 1 := by simp [Hom.one_def]
    congr 1
    funext k
    fin_cases k
    · show η[A ⊗ A] ≫ fst A A ≫ act.act a = η[A ⊗ A] ≫ fst A A
      rw [← Category.assoc, e₁, MonObj.one_comp]
    · show η[A ⊗ A] ≫ snd A A = η[A ⊗ A] ≫ snd A A ≫ act.act (H.bar a)
      rw [← Category.assoc, e₂, MonObj.one_comp]
  · obtain ⟨x, hx⟩ := exists_liftPt gp (fst A A)
    obtain ⟨y, hy⟩ := exists_liftPt gp (snd A A)
    have e : cubeCls _ (cls t.PP.L t.PP.isLB) = cubeCls _ (cls t.PP.L t.PP.isLB) :=
      (cls_cube _ _).symm.trans (((cls_eq_iff _ _).2 (t.adj a)).trans (cls_cube _ _))
    have e' := congrArg (pull (lift x y).left) e
    rw [pull_cubeCls_pre, pull_cubeCls_pre] at e'
    rw [map_sub, sub_eq_zero, pull_cubeCls gp ![x ≫ t.act.act a, y] _ _ (fun k => ?_),
      pull_cubeCls gp ![x, y ≫ t.act.act (H.bar a)] _ _ (fun k => ?_), hc]
    · refine Eq.trans ?_ (e'.trans ?_)
      · congr 1
        funext k
        fin_cases k <;> simp
      · congr 1
        funext k
        fin_cases k <;> simp
    · fin_cases k
      · exact hx
      · exact (pushPt_comp gp y (hact _)).trans (by rw [hy, Category.assoc]; rfl)
    · fin_cases k
      · exact (pushPt_comp gp x (hact a)).trans (by rw [hx, Category.assoc]; rfl)
      · exact hy
end GlobalTheory.TripleDescent
