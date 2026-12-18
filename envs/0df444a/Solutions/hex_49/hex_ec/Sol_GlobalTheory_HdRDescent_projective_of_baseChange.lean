-- Prove2me | solution 1 for GlobalTheory.HdRDescent.projective_of_baseChange
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T03:26:16.737227+00:00
-- url     : https://prove2.me/submissions/0c5e86d1-07ec-4094-a9a1-2f657854eca7

import Mathlib
import Definitions.hex_b6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InfUniv
import Definitions.hex_27.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructureStatement
import Definitions.hex_76.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeTensorModuleCompat
import Definitions.hex_f5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SpanSingletonEqTopIffIsUnitOfIsBaseChange
import Definitions.hex_ec.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IsAbelianSchemeAndExtendOfGenericHoms
import Definitions.hex_b5.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SABBaseChangeSt
import Definitions.hex_e7.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabPull
import Definitions.hex_39.hex_8c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaCore
import Definitions.hex_9a.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DeRhamCohomologyProjectiveModule
import Theorems.hex_a6.hex_54.Thm_GlobalTheory_HdRDescent_baseChange_equiv
import Theorems.hex_86.hex_8a.Thm_GlobalTheory_HdRDescent_tensorModule_eq
import Theorems.hex_24.hex_3b.Thm_GlobalTheory_HdRDescent_bijective_liftSemi_bcMap
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_ab.hex_c9.Thm_GlobalTheory_AbLaw_SecOn_projective
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_d7.hex_42.Thm_GlobalTheory_AddLaw_Represents_equiv
import Theorems.hex_34.hex_af.Thm_GlobalTheory_AddLaw_Represents_of_equiv
import Theorems.hex_21.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_equiv
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act
import Theorems.hex_7e.hex_f0.Thm_GlobalTheory_DeRham_GrpMor_IsBC_corr_iff
import Theorems.hex_dd.hex_41.Thm_GlobalTheory_DeRham_isScalarTower_tensorModule
import Theorems.hex_97.hex_41.Thm_GlobalTheory_Descent_projective
import Theorems.hex_96.hex_85.Thm_GlobalTheory_FlagLocal_Same_symm
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_b7.hex_08.Thm_GlobalTheory_FullSpread_GeomAt_push
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_ef.hex_17.Thm_GlobalTheory_Harm_IsPerp_act
import Theorems.hex_08.hex_0b.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UniformizationBase_AbLocusSmooth_smooth
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_9f.hex_75.Thm_GlobalTheory_IsAffineQuotient_isOpenMap
import Theorems.hex_93.hex_64.Thm_GlobalTheory_KeyFam_SameLam_IsProd_push
import Theorems.hex_05.hex_6e.Thm_GlobalTheory_KeyIsoNormal_NormalIn_push
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_4a.hex_e9.Thm_GlobalTheory_MatchRigid_IsTransport_equiv
import Theorems.hex_96.hex_17.Thm_GlobalTheory_ModFam_IsLev_push
import Theorems.hex_cb.hex_59.Thm_GlobalTheory_MulSplit_IsG_equiv
import Theorems.hex_af.hex_65.Thm_GlobalTheory_PolFan_IsPolFanOn_of_equiv
import Theorems.hex_74.hex_45.Thm_GlobalTheory_PtExt_CupA_alg
import Theorems.hex_73.hex_bf.Thm_GlobalTheory_Published_AbelianDeRham_Free_prim
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_PullInt_alg
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_df.hex_d0.Thm_GlobalTheory_Retract_connectedSpace
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_91.hex_65.Thm_GlobalTheory_T_abelianScheme_firstDeRham_structure
import Theorems.hex_25.hex_ee.Thm_GlobalTheory_TauTwist_QkRel_equiv
import Theorems.hex_be.hex_1d.Thm_GlobalTheory_ThetaCompare_corr_iff
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_4a.hex_18.Thm_GlobalTheory_ThetaMul_alg
import Theorems.hex_73.hex_af.Thm_GlobalTheory_TorsionSections_SecCond_push
import Theorems.hex_2a.hex_07.Thm_GlobalTheory_TorsorUnit_IsTorsorOn_of_equiv
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_03.hex_15.Thm_GlobalTheory_UU_SymSec_alg
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_ce.hex_5a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_dim_of_preconnected
import Theorems.hex_ac.hex_ab.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGrpPullback_pullback
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.UPel GlobalTheory.UPel.Sm GlobalTheory.Cris GlobalTheory.DeRham
open scoped TensorProduct
attribute [local instance] Over.cartesianMonoidalCategory
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.HdRDescent
universe u v
namespace GlobalTheory.HdRDescent
theorem _root_.solution (k K : Type) [Field k] [Field K] [Algebra k K] {O : Type} [CommRing O]
    (A₀ : Over (Sp k)) [GrpObj A₀] [IsCommMonObj A₀] (hA : IsAbelianScheme A₀) (a : OAct O A₀)
    (hB : letI := tensorModule (dp0 K) (𝟙 _) (OAct.pullback (spMap (algebraMap k K)) A₀ a)
      Module.Projective (K ⊗[ℤ] O) (HdR ((Over.pullback (spMap (algebraMap k K))).obj A₀))) :
    letI := tensorModule (dp0 k) (𝟙 _) a
    Module.Projective (k ⊗[ℤ] O) (HdR A₀) := by
  classical
  obtain ⟨g, hg⟩ : ∃ g, SmoothOfRelativeDimension g A₀.hom := by
    have := hA.smooth
    have := hA.geomConnected
    have : ConnectedSpace A₀.left := GeometricallyConnected.connectedSpace A₀.hom A₀.hom.isOpenMap
    exact exists_dim_of_preconnected A₀.hom (Classical.arbitrary _)
  obtain ⟨hFree, -, hBC, -, -⟩ := GlobalTheory.T.abelianScheme_firstDeRham_structure
  have hh := isGrpPullback_pullback A₀ (spMap (algebraMap k K))
  have hbc := (hBC k A₀ g hA hg K _ _ hh).1
  haveI : Module.Finite k (primDR A₀) := (hFree.prim hA hg).1
  have hφ := bijective_liftSemi_bcMap hbc
  have hact : ∀ (x : O) (h : HdR A₀), hbc.bcMap (act (dp0 k) (𝟙 _) a x h) =
      act (dp0 K) (𝟙 _) (OAct.pullback (spMap (algebraMap k K)) A₀ a) x (hbc.bcMap h) := by
    intro x h
    haveI := a.hom x
    haveI := (OAct.pullback (spMap (algebraMap k K)) A₀ a).hom x
    refine hbc.corr_iff.1 ?_
    exact GrpMor.Corr.push (m := Published.AbelianDeRham.bcMor hh) (Published.AbelianDeRham.bcMor hh)
      (a.act x) ((OAct.pullback (spMap (algebraMap k K)) A₀ a).act x)
      (pullback.lift_fst _ _ _).symm (hbc.corr_iff.2 rfl)
  set B := (Over.pullback (spMap (algebraMap k K))).obj A₀
  set b := OAct.pullback (spMap (algebraMap k K)) A₀ a

  haveI : Module.Finite k (HdR A₀) := inferInstance
  letI := oModule a
  letI := oModule b
  haveI := smulComm a
  haveI := smulComm b
  let e : K ⊗[k] HdR A₀ ≃ₗ[K] HdR B := LinearEquiv.ofBijective _ hφ
  haveI : Module.Finite K (HdR B) := Module.Finite.equiv e
  have he : ∀ (x : O) (h : HdR A₀), e (1 ⊗ₜ (x • h)) = x • e (1 ⊗ₜ h) := by
    intro x h
    change liftSemi hbc.bcMap (1 ⊗ₜ act (dp0 k) (𝟙 _) a x h) =
      act (dp0 K) (𝟙 _) b x (liftSemi hbc.bcMap (1 ⊗ₜ h))
    rw [liftSemi_tmul, liftSemi_tmul, one_smul, one_smul, hact]
  obtain ⟨alg, hFF, ⟨e'⟩⟩ := baseChange_equiv k K O (HdR A₀) (HdR B) e he
  have hfinB : letI := tensorModule (dp0 K) (𝟙 _) b; Module.Finite (K ⊗[ℤ] O) (HdR B) := by
    letI := tensorModule (dp0 K) (𝟙 _) b
    haveI := isScalarTower_tensorModule (dp0 K) (𝟙 _) b
    exact Module.Finite.of_restrictScalars_finite K (K ⊗[ℤ] O) (HdR B)
  rw [tensorModule_eq b] at hB hfinB
  rw [tensorModule_eq a]
  letI := alg
  haveI := hFF
  letI : Module (k ⊗[ℤ] O) (HdR A₀) := TensorProduct.Algebra.module
  letI : Module (K ⊗[ℤ] O) (HdR B) := TensorProduct.Algebra.module
  haveI : Module.Projective (K ⊗[ℤ] O) ((K ⊗[ℤ] O) ⊗[k ⊗[ℤ] O] HdR A₀) :=
    Module.Projective.of_equiv e'.symm
  haveI : Module.Finite (K ⊗[ℤ] O) ((K ⊗[ℤ] O) ⊗[k ⊗[ℤ] O] HdR A₀) := Module.Finite.equiv e'.symm
  exact GlobalTheory.Descent.projective (K ⊗[ℤ] O)
end GlobalTheory.HdRDescent
