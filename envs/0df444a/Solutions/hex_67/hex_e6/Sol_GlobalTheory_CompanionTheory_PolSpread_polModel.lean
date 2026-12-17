-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PolSpread.polModel
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:03:14.551905+00:00
-- url     : https://prove2.me/submissions/9b391ce8-139c-4243-9ece-fab071134deb

import Mathlib
import Definitions.hex_a5.hex_a6.Def_CompanionTheory_AutomorphicTheory_TemperedLocalSpectra_ObstructionLifting_H1StructureDimLe
import Definitions.hex_ba.hex_30.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsProjOverOfIsProjOverBase
import Definitions.hex_fe.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_RelAmpleOfAmpleGeometricFibresAbelianScheme
import Definitions.hex_be.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_IsAbelianSchemeOfIsGrpPullback
import Definitions.hex_b4.hex_86.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_AbelianSchemeSpreadsOutStatement
import Definitions.hex_52.hex_33.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_AbelianSchemeModelBaseChangeSubalgebra
import Definitions.hex_05.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_SmoothMorphisms_LineBundleSpreadsOut
import Definitions.hex_2c.hex_7f.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_StableLattices_ExistsNoethModel
import Theorems.hex_9e.hex_d4.Thm_GlobalTheory_CompanionTheory_PolSpread_span_good
import Theorems.hex_99.hex_39.Thm_GlobalTheory_CompanionTheory_PolSpread_exists_fg_span
import Theorems.hex_a8.hex_39.Thm_GlobalTheory_CompanionTheory_PolSpread_relAmple_of_span
import Theorems.hex_59.hex_93.Thm_GlobalTheory_CompanionTheory_PolSpread_exists_noeth_model
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_10.hex_45.Thm_GlobalTheory_AbDual_IsCorrForm_pull
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_ad.hex_e2.Thm_GlobalTheory_CompanionTheory_Ar_Approx_isAbelianScheme_of_isGrpPullback
import Theorems.hex_34.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_Approx_model_passes_to_subalgebra
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_e2.hex_81.Thm_GlobalTheory_FamSiegel_proper
import Theorems.hex_f0.hex_d0.Thm_GlobalTheory_FinEt_IsSplitOfRank_of_isPullback
import Theorems.hex_74.hex_a4.Thm_GlobalTheory_FormalPoint_IsPointOf_pull
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_f8.hex_ff.Thm_GlobalTheory_IsAffineQuotient_of_isPullback
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_22.hex_14.Thm_GlobalTheory_KS_InvHom_pull
import Theorems.hex_c7.hex_b9.Thm_GlobalTheory_ModFam_IsLev_pull
import Theorems.hex_a6.hex_92.Thm_GlobalTheory_MulPull_HasGen_pull
import Theorems.hex_59.hex_20.Thm_GlobalTheory_MulSplit_IsG_pull
import Theorems.hex_28.hex_4e.Thm_GlobalTheory_PolPull_isAbelianScheme_of_isGrpPullback
import Theorems.hex_2b.hex_c3.Thm_GlobalTheory_RatPointConn_of_isPullback
import Theorems.hex_00.hex_fc.Thm_GlobalTheory_Retract_smooth
import Theorems.hex_bd.hex_1d.Thm_GlobalTheory_SS_FrobSub_Raises_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull
import Theorems.hex_a2.hex_5d.Thm_GlobalTheory_Specialise_Specializes_of_isPullback
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_90.hex_26.Thm_GlobalTheory_TorsionLift_Im_pull
import Theorems.hex_e0.hex_ee.Thm_GlobalTheory_TorsionLift_Tp_pull
import Theorems.hex_ba.hex_ef.Thm_GlobalTheory_TorusCoord_IsPointOf_pull
import Theorems.hex_a2.hex_06.Thm_GlobalTheory_UU_IsWt_pull
import Theorems.hex_a0.hex_3b.Thm_GlobalTheory_UnivPol_smooth
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_5e.hex_47.Thm_GlobalTheory_Weight_IsConj_pull
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_fd.hex_b8.Thm_GlobalTheory_ZH_TestMap_smooth
import Theorems.hex_5b.hex_42.Thm_GlobalTheory_ZM_IsGaloisCover_of_isPullback
import Theorems.hex_e9.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_pull
import Theorems.hex_9f.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_pull_isLB
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA
import Theorems.hex_0b.hex_ba.Thm_ReciprocityTheory_L2DbarEstimates_Holo_smooth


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PolSpread
namespace GlobalTheory.CompanionTheory.PolSpread
theorem _root_.solution : PolModel := by
  intro R _ A _ g hA hg L hL hamp
  obtain ⟨S, _, σ, B, _, φ, M, hS, hB, hgB, hp, hM, e⟩ := exists_noeth_model R A g hA hg L hL
  have := hB.proper
  have := hB.smooth
  letI : Algebra S R := σ.toAlgebra
  obtain ⟨C, hC, hsp⟩ := exists_fg_span (good B M) (span_good σ A B hM hL hp.1 e hamp)
  have hCn : IsNoetherianRing C :=
    have := (Subalgebra.fg_iff_finiteType C).1 hC
    Algebra.FiniteType.isNoetherianRing S C
  obtain ⟨inst, φ₁, h₁, h₂, h₃⟩ := GlobalTheory.CompanionTheory.Ar.Approx.model_passes_to_subalgebra S R A B φ hp C
  exact ⟨C, inferInstance, C.val.toRingHom, _, inst, φ₁, M.pull (pullback.fst _ _), hCn,
    GlobalTheory.PolPull.isAbelianScheme_of_isGrpPullback hB h₁,
    (smoothOfRelativeDimension_isStableUnderBaseChange g).of_isPullback (IsPullback.of_hasPullback B.hom _) hgB,
    h₂, pull_isLB hM _, relAmple_of_span (algebraMap S C) B hM _ subset_rfl hsp⟩
end GlobalTheory.CompanionTheory.PolSpread
