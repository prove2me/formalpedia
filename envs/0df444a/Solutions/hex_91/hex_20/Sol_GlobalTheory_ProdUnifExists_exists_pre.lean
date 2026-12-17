-- Prove2me | solution 1 for GlobalTheory.ProdUnifExists.exists_pre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T16:43:38.649513+00:00
-- url     : https://prove2.me/submissions/5bc784a2-091c-4f73-9744-3e86d621417b

import Mathlib
import Definitions.hex_6a.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsBoxGenOfSection
import Definitions.hex_f8.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStrBoxOfIsSumDeg
import Definitions.hex_5e.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsExternalTensorRigidifiedCubicalProductStatement
import Definitions.hex_d0.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGenericFibreProductSumPolarisedAbelianVariStatement
import Definitions.hex_a9.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusExtensionProductOverThickeningOfSumDataStatement
import Definitions.hex_36.hex_ae.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TMulOfBox
import Definitions.hex_16.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProdUnit
import Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GmCharHom
import Definitions.hex_cc.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGeneratingBoxProductOfRestrictedIsosStatement
import Definitions.hex_9d.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigAlongBox
import Definitions.hex_cb.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsLastLast
import Definitions.hex_b1.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompatBox
import Definitions.hex_40.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThickeningProductIsoPreservesCubicalStructureStatement
import Definitions.hex_0a.hex_49.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBoxFamilyProductDegenerationStatement
import Definitions.hex_33.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxFamilyLinearIndependentProductDegenerationStatement
import Definitions.hex_af.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpansionModIdealPowBoxProductEqBoxProductStatement
import Definitions.hex_a8.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmoothDimTensor
import Definitions.hex_09.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FamDimOfExpBij
import Definitions.hex_48.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExpBijOfBasisCard
import Definitions.hex_5f.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UniformisationProductOfUniformisedGroups
import Theorems.hex_17.hex_4d.Thm_GlobalTheory_ProdUnifExists_corr_box
import Theorems.hex_7c.hex_98.Thm_GlobalTheory_ProdUnifExists_exists_gt
import Theorems.hex_d5.hex_5c.Thm_GlobalTheory_ProdUnifExists_thickMap_pG
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_24.hex_3f.Thm_GlobalTheory_Algebraise_thickMap_fstG
import Theorems.hex_53.hex_7a.Thm_GlobalTheory_BoxSymmetry_eSec_comp_hom
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_5e.hex_99.Thm_GlobalTheory_EndCalc_Rep_cub
import Theorems.hex_7d.hex_d3.Thm_GlobalTheory_EvenPull_inv_fst
import Theorems.hex_d8.hex_db.Thm_GlobalTheory_EvenPull_inv_hom_fst
import Theorems.hex_e7.hex_e6.Thm_GlobalTheory_EvenPull_inv_left_comp
import Theorems.hex_f4.hex_63.Thm_GlobalTheory_EvenTriv_Compat_cub
import Theorems.hex_d9.hex_1a.Thm_GlobalTheory_ExpansionValueZero_eSec_fstG
import Theorems.hex_6d.hex_5b.Thm_GlobalTheory_ExpansionValueZero_eSec_pG
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_16.hex_18.Thm_GlobalTheory_InvExt_inv_left_comp
import Theorems.hex_de.hex_65.Thm_GlobalTheory_KS_AdjDlog_thick
import Theorems.hex_17.hex_8c.Thm_GlobalTheory_KS_InvHom_thick
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_0c.hex_56.Thm_GlobalTheory_OddDescent_inv_left_comp
import Theorems.hex_5d.hex_e9.Thm_GlobalTheory_PolDescent_inv_left_comp
import Theorems.hex_dc.hex_60.Thm_GlobalTheory_PowUnif_corr_box
import Theorems.hex_b3.hex_1b.Thm_GlobalTheory_PowUnif_thickMap_pG
import Theorems.hex_06.hex_c0.Thm_GlobalTheory_PrincipalIntegral_sym
import Theorems.hex_f8.hex_4f.Thm_GlobalTheory_ProdUnif_pG_pr
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_ProdUnif_rigAlong_box
import Theorems.hex_ee.hex_7e.Thm_GlobalTheory_ProdUnif_thickMap_nat
import Theorems.hex_17.hex_52.Thm_GlobalTheory_ProdUnif_thick_fstG
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_61.hex_e3.Thm_GlobalTheory_RigCmpPf_eSec_pG
import Theorems.hex_37.hex_bd.Thm_GlobalTheory_SS_NeutralModel_inv_fst
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_28.hex_5d.Thm_GlobalTheory_T_exists_externalTensor_rigidified_cubical_product
import Theorems.hex_3b.hex_57.Thm_GlobalTheory_T_exists_generating_boxProduct_of_restrictedIsos
import Theorems.hex_29.hex_b0.Thm_GlobalTheory_T_exists_genericFibre_product_sumPolarisedAbelianVariety
import Theorems.hex_d2.hex_61.Thm_GlobalTheory_T_thickeningProductIso_preserves_cubicalStructure
import Theorems.hex_1f.hex_6b.Thm_GlobalTheory_TorsionTranslate_eSec_pG
import Theorems.hex_9f.hex_81.Thm_GlobalTheory_UT_CoefField_exists_gt
import Theorems.hex_b1.hex_d7.Thm_GlobalTheory_UT_PullDescent_eSec_fstG
import Theorems.hex_b6.hex_24.Thm_GlobalTheory_UU_ToChart_w_compat
import Theorems.hex_2f.hex_6c.Thm_GlobalTheory_UU_ToChart_w_cub
import Theorems.hex_ad.hex_f5.Thm_GlobalTheory_UU_ToChart_w_even
import Theorems.hex_60.hex_b5.Thm_GlobalTheory_UU_ToChart_w_rig
import Theorems.hex_15.hex_a8.Thm_GlobalTheory_UU_inv_left_comp
import Theorems.hex_d7.hex_13.Thm_GlobalTheory_UnifPullRig_eSec_fstG
import Theorems.hex_79.hex_54.Thm_GlobalTheory_UnifPullRig_eSec_pG
import Theorems.hex_94.hex_67.Thm_GlobalTheory_UnifPullRig_thickMap_fstG
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_ec.hex_50.Thm_GlobalTheory_UnramTorsion_w_even
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_54.hex_3b.Thm_P2M_GlobalTheory_LevelCompat_thickMap_O__cc5aa398615b
import Theorems.hex_7e.hex_ce.Thm_P2M_GlobalTheory_ProdUnif_compat_box__fcfb71868bc4
import Theorems.hex_eb.hex_6e.Thm_P2M_GlobalTheory_ProdUnif_even_box__4bd2354c18dd
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_09.hex_fa.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_gt
import Theorems.hex_bb.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_ZeroLinearity_eSec_pG
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef GlobalTheory.PolDeg GlobalTheory.Mum
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.MumFam GlobalTheory.MumProd
open GlobalTheory GlobalTheory.ProdUnifExists
open GlobalTheory.ProdUnif
open ReciprocityTheory.ChartRestriction.G.DVR
variable {R : Type} [CommRing R] [IsDomain R] {I : Ideal R} {D₁ D₂ D : DegData R I}
  {A₁ A₂ A : PolAV (Sp (FractionRing R))} {G₁ G₂ : Over (Sp R)}
  [GrpObj G₁] [IsCommMonObj G₁] [GrpObj G₂] [IsCommMonObj G₂]
  {p₁ : D.toPre.P.A ⟶ D₁.toPre.P.A} {p₂ : D.toPre.P.A ⟶ D₂.toPre.P.A} {q₁ : D.toPre.X →+ D₁.toPre.X}
  {q₂ : D.toPre.X →+ D₂.toPre.X} {a₁ : A.A ⟶ A₁.A} {a₂ : A.A ⟶ A₂.A}
set_option maxHeartbeats 1600000
namespace GlobalTheory.ProdUnifExists
theorem _root_.solution (hD : IsSumDeg D.toPre D₁.toPre D₂.toPre p₁ p₂ q₁ q₂) (hA : IsSumPolAV A A₁ A₂ a₁ a₂)
    (U₁ : UnifPre I D₁ A₁ G₁) (U₂ : UnifPre I D₂ A₂ G₂)
    (wM : LB.Iso D.toPre.P.L (extLB D₁.toPre.P.L D₂.toPre.P.L p₁.left p₂.left))
    (hM : StrBox p₁ p₂ wM D.toPre.rig D₁.toPre.rig D₂.toPre.rig D.toPre.cub.t D₁.toPre.cub.t D₂.toPre.cub.t
      D.toPre.sym D₁.toPre.sym D₂.toPre.sym) :
    ∃ (U : UnifPre I D A (G₁ ⊗ G₂)) (wL : LB.Iso U.LG.L (extLB U₁.LG.L U₂.LG.L (fst G₁ G₂).left (snd G₁ G₂).left)),
      IsProdUnif U₁ U₂ U p₁ p₂ q₁ q₂ a₁ a₂ ∧ wL.IsGen ∧
      (∀ e x, IsBoxGen (Y := (thickObj R I e (G₁ ⊗ G₂)).left) (Y₁ := (thickObj R I e G₁).left)
        (Y₂ := (thickObj R I e G₂).left) wM ((Over.pullback (thick R I e)).map (fst G₁ G₂)).left
        ((Over.pullback (thick R I e)).map (snd G₁ G₂)).left ((U.gt e).t x) ((U₁.gt e).t (q₁ x)) ((U₂.gt e).t (q₂ x))) ∧
      ∀ e, BoxSq (T := (thickObj R I e (G₁ ⊗ G₂)).left) (T₁ := (thickObj R I e G₁).left)
        (T₂ := (thickObj R I e G₂).left) wM wL (U.w e) (U₁.w e) (U₂.w e) ((Over.pullback (thick R I e)).map (fst G₁ G₂)).left
        ((Over.pullback (thick R I e)).map (snd G₁ G₂)).left := by
  obtain ⟨wM_gen, mr, mc, ms⟩ := hM
  obtain ⟨gen, gen_hom, gen₁, gen₂, ext⟩ := GlobalTheory.T.exists_genericFibre_product_sumPolarisedAbelianVariety R I D₁ A₁ G₁ U₁ D₂ A₂ G₂ U₂ A a₁ a₂ hA
  obtain ⟨L, c, s, wL, s_gen, s_rig, hwLgen, lr, lc, ls⟩ := GlobalTheory.T.exists_externalTensor_rigidified_cubical_product _ G₁ G₂ U₁.LG U₂.LG U₁.cubG U₂.cubG U₁.symG U₂.symG
    U₁.symG_gen U₂.symG_gen U₁.symG_rig U₂.symG_rig
  choose gt hq₁ hq₂ hi₁ hi₂ ht using fun e => exists_gt hD wM wM_gen mc e (U₁.gt e) (U₂.gt e)
  have hp₁ : ∀ e, (gt e).pG.left ≫ p₁.left = ((Over.pullback (thick R I e)).map (fst G₁ G₂)).left ≫ (U₁.gt e).pG.left :=
    fun e => congrArg (fun z => z.left) (pG_pr (hq₁ e))
  have hp₂ : ∀ e, (gt e).pG.left ≫ p₂.left = ((Over.pullback (thick R I e)).map (snd G₁ G₂)).left ≫ (U₂.gt e).pG.left :=
    fun e => congrArg (fun z => z.left) (pG_pr (hq₂ e))
  choose w w_gen Q using fun e => GlobalTheory.T.exists_generating_boxProduct_of_restrictedIsos (T := (thickObj R I e (G₁ ⊗ G₂)).left) (T₁ := (thickObj R I e G₁).left)
    (T₂ := (thickObj R I e G₂).left) wM wL (U₁.w e) (U₂.w e) D.toPre.P.isLB D₁.toPre.P.isLB D₂.toPre.P.isLB L.isLB
    U₁.LG.isLB U₂.LG.isLB (hp₁ e) (hp₂ e) (thick_fstG I e _) (thick_fstG I e _) wM_gen hwLgen (U₁.w_gen e) (U₂.w_gen e)
  have gq := thickMap_pG hD U₁ U₂ gt hp₁ hp₂
  have := U₁.smooth
  have := U₂.smooth
  have := U₁.separated
  have := U₂.separated
  refine ⟨{
      smooth := inferInstanceAs (Smooth (pullback.fst G₁.hom G₂.hom ≫ G₁.hom))
      separated := inferInstanceAs (IsSeparated (pullback.fst G₁.hom G₂.hom ≫ G₁.hom))
      gen := gen
      gen_hom := gen_hom
      LG := L
      cubG := c
      symG := s
      symG_gen := s_gen
      symG_rig := s_rig
      ext := ext L.L wL L.isLB hwLgen
      gt := gt
      gt_q := gq
      gt_t := fun e χ => corr_box (Y := (thickObj R I e (G₁ ⊗ G₂)).left) (Y₁ := (thickObj R I e G₁).left)
        (Y₂ := (thickObj R I e G₂).left) (W := (thickObj R I (e + 1) (G₁ ⊗ G₂)).left)
        (W₁ := (thickObj R I (e + 1) G₁).left) (W₂ := (thickObj R I (e + 1) G₂).left)
        D.toPre.P.isLB D₁.toPre.P.isLB D₂.toPre.P.isLB (LevelCompat.thickMap_Oφ (gt e) (gt (e + 1)) (gq e) χ)
        (thickMap_nat I e _) (thickMap_nat I e _) (ht e χ) (ht (e + 1) χ) (U₁.gt_t e _) (U₂.gt_t e _)
      w := w
      w_gen := w_gen
      w_rig := fun e => GlobalTheory.ProdUnif.rigAlong_box (T := (thickObj R I e (G₁ ⊗ G₂)).left) (T₁ := (thickObj R I e G₁).left)
        (T₂ := (thickObj R I e G₂).left) wM wL (U₁.w e) (U₂.w e) D.toPre.P.isLB D₁.toPre.P.isLB D₂.toPre.P.isLB L.isLB
        U₁.LG.isLB U₂.LG.isLB (hp₁ e) (hp₂ e) (thick_fstG I e _) (thick_fstG I e _) (w e) (Q e)
        (eSec (thickObj R I e (G₁ ⊗ G₂))) (eSec (thickObj R I e G₁)) (eSec (thickObj R I e G₂)) (thick R I e)
        L.rig U₁.LG.rig U₂.LG.rig D.toPre.rig D₁.toPre.rig D₂.toPre.rig
        (BoxSymmetry.eSec_comp_hom ((Over.pullback (thick R I e)).map (fst G₁ G₂))) (BoxSymmetry.eSec_comp_hom ((Over.pullback (thick R I e)).map (snd G₁ G₂)))
        (UnifPullRig.eSec_fstG I e _) (UnifPullRig.eSec_pG I (gt e)) (UnifPullRig.eSec_fstG I e _)
        (UnifPullRig.eSec_pG I (U₁.gt e)) (UnifPullRig.eSec_fstG I e _) (UnifPullRig.eSec_pG I (U₂.gt e)) lr mr
        (U₁.w_rig e) (U₂.w_rig e)
      w_even := fun e => by
        have := (gt e).q_hom
        have := (U₁.gt e).q_hom
        have := (U₂.gt e).q_hom
        exact GlobalTheory.ProdUnif.even_box₂ (T := (thickObj R I e (G₁ ⊗ G₂)).left) (T₁ := (thickObj R I e G₁).left)
          (T₂ := (thickObj R I e G₂).left) wM wL (U₁.w e) (U₂.w e) D.toPre.P.isLB D₁.toPre.P.isLB D₂.toPre.P.isLB
          L.isLB U₁.LG.isLB U₂.LG.isLB (hp₁ e) (hp₂ e) (thick_fstG I e _) (thick_fstG I e _) (w e) (Q e)
          (ι[thickObj R I e (G₁ ⊗ G₂)]).left (ι[thickObj R I e G₁]).left (ι[thickObj R I e G₂]).left
          s U₁.symG U₂.symG D.toPre.sym D₁.toPre.sym D₂.toPre.sym
          (EvenPull.inv_left_comp ((Over.pullback (thick R I e)).map (fst G₁ G₂))) (EvenPull.inv_left_comp ((Over.pullback (thick R I e)).map (snd G₁ G₂)))
          (EvenPull.inv_fst _ (G₁ ⊗ G₂)) (EvenPull.inv_hom_fst _ _ (gt e).q) (EvenPull.inv_fst _ G₁)
          (EvenPull.inv_hom_fst _ _ (U₁.gt e).q) (EvenPull.inv_fst _ G₂) (EvenPull.inv_hom_fst _ _ (U₂.gt e).q) ls ms
          (U₁.w_even e) (U₂.w_even e)
      w_cub := fun e => GlobalTheory.T.thickeningProductIso_preserves_cubicalStructure R I D₁ A₁ G₁ U₁ D₂ A₂ G₂ U₂ D p₁ p₂ q₁ q₂ hD wM L.L c.t wL L.isLB mc lc e (gt e) (hp₁ e)
        (hp₂ e) (w e) (Q e)
      w_compat := fun e => GlobalTheory.ProdUnif.compat_box₂ (T := (thickObj R I e (G₁ ⊗ G₂)).left) (T₁ := (thickObj R I e G₁).left)
        (T₂ := (thickObj R I e G₂).left) wM wL (U₁.w e) (U₂.w e) D.toPre.P.isLB D₁.toPre.P.isLB D₂.toPre.P.isLB L.isLB
        U₁.LG.isLB U₂.LG.isLB (hp₁ e) (hp₂ e) (thick_fstG I e _) (thick_fstG I e _) (w e) (Q e)
        (T' := (thickObj R I (e + 1) (G₁ ⊗ G₂)).left) (T₁' := (thickObj R I (e + 1) G₁).left)
        (T₂' := (thickObj R I (e + 1) G₂).left) (w (e + 1)) (U₁.w (e + 1)) (U₂.w (e + 1)) (Q (e + 1))
        (thickMap R I e (G₁ ⊗ G₂)) (thickMap R I e G₁) (thickMap R I e G₂) (thickMap_nat I e _) (thickMap_nat I e _)
        (UnifPullRig.thickMap_fstG I e _) (gq e) (UnifPullRig.thickMap_fstG I e _) (U₁.gt_q e)
        (UnifPullRig.thickMap_fstG I e _) (U₂.gt_q e) (U₁.w_compat e) (U₂.w_compat e) },
    wL, ⟨gen₁, gen₂, ⟨wL, hwLgen⟩, hq₁, hq₂, hi₁, hi₂⟩, hwLgen, ht, Q⟩
end GlobalTheory.ProdUnifExists
