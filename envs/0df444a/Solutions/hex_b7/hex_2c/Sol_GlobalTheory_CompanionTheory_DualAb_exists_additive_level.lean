-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DualAb.exists_additive_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-10T11:48:20.692949+00:00
-- url     : https://prove2.me/submissions/2095895d-cd8b-4094-beab-c30c5f71e18c

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_05.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_LineBundleSpreadsOut
import Definitions.hex_d7.hex_76.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LineBundleIsoDescendsToSubringOfFinset
import Definitions.hex_b1.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftLeftFst
import Definitions.hex_6e.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAdditiveLiftIff
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Definitions.hex_3a.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_TheoremOfCubeTwoProjectiveFactors
import Definitions.hex_5f.hex_a8.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsPointOfIsAffine
import Theorems.hex_4d.hex_dc.Thm_GlobalTheory_CompanionTheory_DualAb_lbIso_uni_iff
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_0c.hex_83.Thm_GlobalTheory_AbDual_isAdditive_iff
import Theorems.hex_ba.hex_42.Thm_GlobalTheory_AbDual_pull_evc
import Theorems.hex_57.hex_e8.Thm_GlobalTheory_AbLaw_CubeGen_TrivAt_comp
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_d0.hex_a1.Thm_GlobalTheory_AbelianExp_HolOn_comp
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_08.hex_b9.Thm_GlobalTheory_AutFin_Acts_comp
import Theorems.hex_e9.hex_fa.Thm_GlobalTheory_BirigidLift_evc_of_cls
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_77.hex_1d.Thm_GlobalTheory_ComplexPointsGroup_IsContFamily_comp
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_50.hex_22.Thm_GlobalTheory_DedekindExt_Agree_comp
import Theorems.hex_b3.hex_d5.Thm_GlobalTheory_Degen_FormalEmb_Rel_comp
import Theorems.hex_3e.hex_6b.Thm_GlobalTheory_EvenTriv_Compat_ev
import Theorems.hex_3a.hex_b0.Thm_GlobalTheory_Ex_RealAt_comp
import Theorems.hex_28.hex_c8.Thm_GlobalTheory_FamRep_IsTM_comp
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_a7.hex_09.Thm_GlobalTheory_FormalPoint_HasCoords_comp
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_cf.hex_b9.Thm_GlobalTheory_FormalValue_HasCoords_comp
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_01.hex_78.Thm_GlobalTheory_FrameFinite_Det_comp
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_e9.hex_d2.Thm_GlobalTheory_GenSystem_Rel_comp
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_84.hex_95.Thm_GlobalTheory_HolHom_HolAt_comp
import Theorems.hex_25.hex_f7.Thm_GlobalTheory_HolHom_IsDerivAt_comp
import Theorems.hex_e0.hex_2d.Thm_GlobalTheory_IntegralExpansion_SecIsMul_comp
import Theorems.hex_25.hex_3e.Thm_GlobalTheory_IsAdicFamily_comp
import Theorems.hex_d4.hex_fc.Thm_GlobalTheory_IsAlgebraicIn_comp
import Theorems.hex_68.hex_4a.Thm_GlobalTheory_IsGradedMap_comp
import Theorems.hex_e0.hex_0a.Thm_GlobalTheory_IsPolynomialFunction_comp
import Theorems.hex_e0.hex_3d.Thm_GlobalTheory_IsRigFrame_comp
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_e1.hex_6e.Thm_GlobalTheory_KTrivSpread_TrivAlong_comp
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_e2.hex_15.Thm_GlobalTheory_LevQuot_SemiTwist_comp
import Theorems.hex_25.hex_17.Thm_GlobalTheory_LevelTheta_Above_comp
import Theorems.hex_3d.hex_69.Thm_GlobalTheory_LocLift_HasLifts_lift
import Theorems.hex_f2.hex_97.Thm_GlobalTheory_LocLift_IsExp_comp
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_f3.hex_a9.Thm_GlobalTheory_MapToProj_Propor_comp
import Theorems.hex_35.hex_34.Thm_GlobalTheory_MemKL_comp
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_ed.hex_b0.Thm_GlobalTheory_PerfectPairing_Val_comp
import Theorems.hex_53.hex_87.Thm_GlobalTheory_PowUnif_IsHolFamily_comp
import Theorems.hex_4f.hex_7f.Thm_GlobalTheory_PureType_IsHomFamily_comp
import Theorems.hex_55.hex_91.Thm_GlobalTheory_RelExp_HolAt_comp
import Theorems.hex_cf.hex_35.Thm_GlobalTheory_RepUniq_Frame_comp
import Theorems.hex_6d.hex_ab.Thm_GlobalTheory_RepUniq_Same_comp
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_1f.hex_25.Thm_GlobalTheory_RigidGeneric_Pulls_comp
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_a8.hex_d7.Thm_GlobalTheory_SS_FrobLB_Fix_comp
import Theorems.hex_ae.hex_dc.Thm_GlobalTheory_SS_FrobSub_Raises_comp
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_97.hex_b5.Thm_GlobalTheory_SS_Translates_Ext_comp
import Theorems.hex_87.hex_75.Thm_GlobalTheory_SecRingIso_Corresp_comp
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_92.hex_f3.Thm_GlobalTheory_SepPoints_SameGerms_comp
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_c5.hex_cf.Thm_GlobalTheory_SpecialTorsion_Killed_comp
import Theorems.hex_18.hex_14.Thm_GlobalTheory_Specialise_Specializes_comp
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_85.hex_b3.Thm_GlobalTheory_TUniq_Compat_comp
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_6f.hex_f9.Thm_GlobalTheory_ThetaAffineGlue_IsMap_comp
import Theorems.hex_7b.hex_0a.Thm_GlobalTheory_ThetaCocycle_PullsBack_comp
import Theorems.hex_d2.hex_11.Thm_GlobalTheory_ThetaSpecialise_IsPull_comp
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_96.hex_c1.Thm_GlobalTheory_TrivSubscheme_LocTrivOver_comp
import Theorems.hex_b3.hex_33.Thm_GlobalTheory_TrivSubscheme_TrivOver_comp
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_UU_CubWeil_comp
import Theorems.hex_e9.hex_35.Thm_GlobalTheory_UU_InK_comp
import Theorems.hex_5e.hex_67.Thm_GlobalTheory_UU_IsCPMap_comp
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_0d.hex_0b.Thm_GlobalTheory_UU_RedOnto_Coords_comp
import Theorems.hex_21.hex_61.Thm_GlobalTheory_Unif_PolyStep_Rel_comp
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_bc.hex_b1.Thm_GlobalTheory_WeilCube_IsRatio_comp
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_bf.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_comp
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d6.hex_62.Thm_GlobalTheory_ZJ_KerSubgroup_Rel_comp
import Theorems.hex_4f.hex_ed.Thm_GlobalTheory_ZM_NearBuild_FibData_comp
import Theorems.hex_0c.hex_17.Thm_GlobalTheory_ZM_TMap_comp
import Theorems.hex_06.hex_95.Thm_GlobalTheory_ZM_UnivProp_TBy_comp
import Theorems.hex_00.hex_3e.Thm_GlobalTheory_ZV_ActsBy_comp
import Theorems.hex_c2.hex_14.Thm_GlobalTheory_exists_finset_lbIso_adjoin
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_55.hex_af.Thm_ReciprocityTheory_L2DbarEstimates_CkR_comp
import Theorems.hex_fd.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_comp
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw GlobalTheory.CechPic GlobalTheory.AbDual CompanionTheory.ObstructionTrivialLocus
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DualAb
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A]
namespace GlobalTheory.CompanionTheory.DualAb
theorem _root_.solution (hA : IsAbelianScheme A) {C D : Type} [CommRing C] [CommRing D] [IsNoetherianRing D]
    (i : D →+* C) (tD : Sp D ⟶ Sp R) {M : LB (A ⊗ Over.mk (spMap i ≫ tD)).left} (hM : M.IsLB) (hadd : IsAdditive M)
    {N : LB (A ⊗ Over.mk tD).left} (hN : N.IsLB)
    (e : cls M hM = evc hN (fst A _)
      (snd A _ ≫ (Over.homMk (spMap i) rfl : Over.mk (spMap i ≫ tD) ⟶ Over.mk tD))) :
    ∃ (D₁ : Type) (_ : CommRing D₁) (j : D →+* D₁) (i₁ : D₁ →+* C), IsNoetherianRing D₁ ∧ i₁.comp j = i ∧
      IsAdditive (ev N (fst A (Over.mk (spMap j ≫ tD)))
        (snd A _ ≫ (Over.homMk (spMap j) rfl : Over.mk (spMap j ≫ tD) ⟶ Over.mk tD))) := by
  letI := i.toAlgebra
  haveI := hA.proper
  let T₀ : Over (Sp R) := Over.mk tD
  let u : Over.mk (spMap i ≫ tD) ⟶ T₀ := Over.homMk (spMap i) rfl
  let τ : A ⊗ (A ⊗ T₀) ⟶ T₀ := snd A _ ≫ snd A T₀
  let pB : (A ⊗ (A ⊗ T₀)).left ⟶ Sp D := τ.left
  have q₁ : ∀ T : Over (Sp R), QuasiCompact (snd A T).left := fun T ↦
    inferInstanceAs (QuasiCompact (pullback.snd A.hom T.hom))
  have q₂ : ∀ T : Over (Sp R), QuasiSeparated (snd A T).left := fun T ↦
    inferInstanceAs (QuasiSeparated (pullback.snd A.hom T.hom))
  haveI : QuasiCompact pB := by
    have := q₁ T₀
    have := q₁ (A ⊗ T₀)
    exact inferInstanceAs (QuasiCompact ((snd A (A ⊗ T₀)).left ≫ (snd A T₀).left))
  haveI : QuasiSeparated pB := by
    have := q₂ T₀
    have := q₂ (A ⊗ T₀)
    exact inferInstanceAs (QuasiSeparated ((snd A (A ⊗ T₀)).left ≫ (snd A T₀).left))
  have hE : (uniE N).IsLB := pull_isLB hN _
  have hF : (uniF N).IsLB := isLB_tens (pull_isLB hN _) (pull_isLB hN _)
  let fC := pullback.fst pB (spMap (algebraMap D C))
  let c : Over.mk (fC ≫ (A ⊗ (A ⊗ T₀)).hom) ⟶ A ⊗ (A ⊗ T₀) := Over.homMk fC rfl
  have wτ : pB ≫ tD = (A ⊗ (A ⊗ T₀)).hom := Over.w τ
  let τc : Over.mk (fC ≫ (A ⊗ (A ⊗ T₀)).hom) ⟶ Over.mk (spMap i ≫ tD) :=
    Over.homMk (pullback.snd pB _) (by
      show pullback.snd pB (spMap (algebraMap D C)) ≫ spMap i ≫ tD = fC ≫ (A ⊗ (A ⊗ T₀)).hom
      rw [← wτ, ← Category.assoc, ← Category.assoc]
      exact congrArg (· ≫ tD) (pullback.condition (f := pB) (g := spMap (algebraMap D C))).symm)
  have hc : c ≫ τ = τc ≫ u := Over.OverMorphism.ext (pullback.condition (f := pB) (g := spMap (algebraMap D C)))
  have H := (lbIso_uni_iff hN c).2 (by
    have hc' : c ≫ snd A _ ≫ snd A T₀ = τc ≫ u := hc
    rw [hc', ← GlobalTheory.BirigidLift.evc_of_cls hN hM e, ← GlobalTheory.BirigidLift.evc_of_cls hN hM e,
      ← GlobalTheory.BirigidLift.evc_of_cls hN hM e]
    exact (isAdditive_iff hM).1 hadd _ _ _ _)
  obtain ⟨s, H₁⟩ := GlobalTheory.exists_finset_lbIso_adjoin pB _ _ hE hF H
  let D₁ := Algebra.adjoin D (s : Set C)
  let j : D →+* D₁ := algebraMap D D₁
  haveI : Algebra.FiniteType D D₁ := (Subalgebra.fg_iff_finiteType _).1 (Subalgebra.fg_adjoin_finset s)
  refine ⟨D₁, inferInstance, j, D₁.val.toRingHom, Algebra.FiniteType.isNoetherianRing D _,
    RingHom.ext fun x ↦ rfl, ?_⟩
  let f₁ := pullback.fst pB (spMap (algebraMap D D₁))
  let c₁ : Over.mk (f₁ ≫ (A ⊗ (A ⊗ T₀)).hom) ⟶ A ⊗ (A ⊗ T₀) := Over.homMk f₁ rfl
  have K := (lbIso_uni_iff hN c₁).1 H₁
  let v : Over.mk (spMap j ≫ tD) ⟶ T₀ := Over.homMk (spMap j) rfl
  have hN₁ : (ev N (fst A (Over.mk (spMap j ≫ tD))) (snd A _ ≫ v)).IsLB := pull_isLB hN _
  refine (isAdditive_iff hN₁).2 fun Y a a' t ↦ ?_
  rw [GlobalTheory.BirigidLift.evc_of_cls hN hN₁ rfl, GlobalTheory.BirigidLift.evc_of_cls hN hN₁ rfl,
    GlobalTheory.BirigidLift.evc_of_cls hN hN₁ rfl]
  obtain ⟨y, hy⟩ : ∃ y : Y ⟶ A ⊗ (A ⊗ T₀), y = lift a (lift a' (t ≫ v)) := ⟨_, rfl⟩
  have y₁ : y ≫ fst A _ = a := by rw [hy, lift_fst]
  have y₂ : y ≫ snd A _ ≫ fst A T₀ = a' := by rw [hy, lift_snd_assoc, lift_fst]
  have y₃ : y ≫ snd A _ ≫ snd A T₀ = t ≫ v := by rw [hy, lift_snd_assoc, lift_snd]
  have w : y.left ≫ pB = t.left ≫ spMap (algebraMap D D₁) := congrArg (fun q ↦ q.left) y₃
  let g : Y ⟶ Over.mk (f₁ ≫ (A ⊗ (A ⊗ T₀)).hom) := Over.homMk (pullback.lift y.left t.left w) (by
    show pullback.lift y.left t.left w ≫ f₁ ≫ (A ⊗ (A ⊗ T₀)).hom = Y.hom
    rw [pullback.lift_fst_assoc]
    exact Over.w y)
  have hg : g ≫ c₁ = y := Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  have K' := congrArg (CechPic.pull g.left) K
  rw [map_add, pull_evc, pull_evc, pull_evc, MonObj.comp_mul, ← Category.assoc g, ← Category.assoc g,
    ← Category.assoc g, hg, y₁, y₂, y₃] at K'
  exact K'
end GlobalTheory.CompanionTheory.DualAb
