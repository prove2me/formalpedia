-- Prove2me | solution 1 for GlobalTheory.RealMult.Obj.exists_detGen_holUnif
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:20:43.775816+00:00
-- url     : https://prove2.me/submissions/fb292a78-5fe2-4a77-aef1-5593d7b93a05

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_b9.hex_86.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_EqZeroOfFderivEqZero
import Definitions.hex_08.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsDiagonalCoordinatesOfDeterminantCondition
import Definitions.hex_16.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDetGenHolUnif
import Theorems.hex_a0.hex_73.Thm_Formalism_L2_Pj_FJ_FnVia_smul_apply
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_83.hex_1b.Thm_GlobalTheory_AmpleSpan_IsRatio_unique
import Theorems.hex_57.hex_9c.Thm_GlobalTheory_ArcTransport_GtRel_unique
import Theorems.hex_5d.hex_df.Thm_GlobalTheory_ArcTransport_IsTransport_unique
import Theorems.hex_a3.hex_e2.Thm_GlobalTheory_CM_Ell_HasPeriod_unique
import Theorems.hex_74.hex_c7.Thm_GlobalTheory_Cartier_SecMaps_unique
import Theorems.hex_f7.hex_ed.Thm_GlobalTheory_CommonField_Curve_isTangent
import Theorems.hex_48.hex_11.Thm_GlobalTheory_ConstFam_IsFETranslate_unique
import Theorems.hex_07.hex_e2.Thm_GlobalTheory_ConstFam_SecThrough_unique
import Theorems.hex_c7.hex_bb.Thm_GlobalTheory_DiagCoord_exists_diff_linear
import Theorems.hex_16.hex_45.Thm_GlobalTheory_Diag_transpose_apply
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_6f.hex_37.Thm_GlobalTheory_EndCalc_Rep_unique
import Theorems.hex_04.hex_1d.Thm_GlobalTheory_Ex_OneGen_ThG_unique
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_e1.hex_54.Thm_GlobalTheory_FormalPoint_HasCoords_unique
import Theorems.hex_48.hex_af.Thm_GlobalTheory_FormalPoint_IsPointOf_unique
import Theorems.hex_34.hex_7e.Thm_GlobalTheory_FormalValue_IsTau_unique
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_0d.hex_0e.Thm_GlobalTheory_FrameCmp_Ind_unique
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_eb.hex_b7.Thm_GlobalTheory_FrameGen_Rel_unique
import Theorems.hex_0c.hex_55.Thm_GlobalTheory_FrameGen_TraitBasis_unique
import Theorems.hex_75.hex_73.Thm_GlobalTheory_FramedBaseChange_unique
import Theorems.hex_61.hex_76.Thm_GlobalTheory_FullPoint_IsFibre_ext
import Theorems.hex_00.hex_d6.Thm_GlobalTheory_HasQExpansion_unique
import Theorems.hex_c8.hex_6d.Thm_GlobalTheory_HeckeTate_IsPart_unique
import Theorems.hex_26.hex_b0.Thm_GlobalTheory_HeckeTate_IsUnimod_ext
import Theorems.hex_c8.hex_ee.Thm_GlobalTheory_HolHom_IsDerivAt_unique
import Theorems.hex_32.hex_79.Thm_GlobalTheory_IndefiniteRowSideFullHecke_LogarithmicDifferentialCharacter_HasPeriod_unique
import Theorems.hex_13.hex_a8.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodMapPresentation_Presents_unique
import Theorems.hex_29.hex_46.Thm_GlobalTheory_IsHilbertPoly_unique
import Theorems.hex_95.hex_82.Thm_GlobalTheory_IsRatioFamily_unique
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_IsVecOver_isTangent
import Theorems.hex_f6.hex_01.Thm_GlobalTheory_KeyFam_SameLam_IsProd_unique
import Theorems.hex_8b.hex_67.Thm_GlobalTheory_KeyRoot_IsValAt_map
import Theorems.hex_c2.hex_f3.Thm_GlobalTheory_KeyRoot_IsVal_map
import Theorems.hex_1b.hex_10.Thm_GlobalTheory_KeyRoot_IsVal_unique
import Theorems.hex_56.hex_1f.Thm_GlobalTheory_KeySmoothBase_ValueAt_unique
import Theorems.hex_65.hex_fb.Thm_GlobalTheory_KeyVia_Via_unique
import Theorems.hex_9c.hex_31.Thm_GlobalTheory_LevCover_RepTors_ext
import Theorems.hex_b1.hex_23.Thm_GlobalTheory_LocM_At_GIso_ext
import Theorems.hex_3c.hex_7f.Thm_GlobalTheory_LocM_At_GIso_symm_symm
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_35.hex_66.Thm_GlobalTheory_MapToProj_Propor_unique
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_bc.hex_b4.Thm_GlobalTheory_PerfectPairing_Val_unique
import Theorems.hex_5f.hex_87.Thm_GlobalTheory_QBox_SV_unique
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_30.hex_29.Thm_GlobalTheory_SS_ArcInf_Red_unique
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_15.hex_b9.Thm_GlobalTheory_SS_GI_Via_unique
import Theorems.hex_0a.hex_f3.Thm_GlobalTheory_SecGlue_Can_unique
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_13.hex_a5.Thm_GlobalTheory_SecRingIso_Corresp_unique
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_74.hex_bd.Thm_GlobalTheory_SecRingIso_FnCorresp_unique
import Theorems.hex_37.hex_6f.Thm_GlobalTheory_SegreCoord_Loc_unique
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_79.hex_0e.Thm_GlobalTheory_Specialise_Specializes_unique
import Theorems.hex_94.hex_0d.Thm_GlobalTheory_SqZero_IsAway_ext
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_a0.hex_f7.Thm_GlobalTheory_SymFrame_HasGen_unique
import Theorems.hex_c3.hex_af.Thm_GlobalTheory_TUniq_Compat_unique
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_bb.hex_98.Thm_GlobalTheory_ThetaAffineGlue_unique
import Theorems.hex_30.hex_ba.Thm_GlobalTheory_ThetaFn_HasAnConst_unique
import Theorems.hex_54.hex_65.Thm_GlobalTheory_ThetaFn_IsPullConst_unique
import Theorems.hex_ac.hex_df.Thm_GlobalTheory_ThetaReal_UnivBasis_unique
import Theorems.hex_f9.hex_91.Thm_GlobalTheory_ThetaTranslate_ActVal_unique
import Theorems.hex_9a.hex_69.Thm_GlobalTheory_ThetaTranslate_IsPhiTranslate_unique
import Theorems.hex_2d.hex_5a.Thm_GlobalTheory_ThetaUnit_IsPullTerm_unique
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_9a.hex_9d.Thm_GlobalTheory_TorusTransfer_tangent_bijective
import Theorems.hex_9e.hex_c5.Thm_GlobalTheory_TorusUnit_IsCharNear_unique
import Theorems.hex_66.hex_da.Thm_GlobalTheory_UU_CubWeil_unique
import Theorems.hex_f4.hex_07.Thm_GlobalTheory_UU_RedOnto_Coords_unique
import Theorems.hex_7f.hex_54.Thm_GlobalTheory_UU_TorusCompat_unique
import Theorems.hex_5a.hex_72.Thm_GlobalTheory_VB_IsMaxSubDeg_unique
import Theorems.hex_f5.hex_84.Thm_GlobalTheory_WeierstrassCurve_IsAddLawHom_unique
import Theorems.hex_96.hex_0e.Thm_GlobalTheory_ZH_PowSec_GV_unique
import Theorems.hex_a8.hex_e3.Thm_GlobalTheory_ZH_PowSec_Ratio_unique
import Theorems.hex_27.hex_f7.Thm_GlobalTheory_ZH_RatModel_IsHom_unique
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_c3.hex_1c.Thm_GlobalTheory_ZH_SecValue_ValM_unique
import Theorems.hex_a1.hex_c0.Thm_GlobalTheory_ZH_TorusVal_NormIs_unique
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_ZJ_GenericTorus_Rel_unique
import Theorems.hex_1d.hex_6a.Thm_GlobalTheory_ZJ_TestNorm_IsLift_unique
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_ZM_Coord_unique
import Theorems.hex_ac.hex_f3.Thm_GlobalTheory_ZM_UnivProp_TBy_unique
import Theorems.hex_8f.hex_de.Thm_GlobalTheory_ZV_MapDeg_unique
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_d6.hex_dd.Thm_ReciprocityTheory_L2DbarEstimates_C_ext
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_ff.hex_1c.Thm_ReciprocityTheory_L2DbarEstimates_ext
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LocM.At.GIso.symm_symm



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult
namespace GlobalTheory.RealMult
namespace Obj
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F] (𝔠 : FracId F) (X : Obj F 𝔠 (Sp ℂ)) (L : LB X.A.left)
    (u : HolUnif X.A L (Module.finrank ℚ F)) (κ : ℂ), κ ≠ 0 →
    ∃ δ : X.DetGen, ∀ (v : Fin (Module.finrank ℚ F) → X.Lie)
      (W : Matrix (Fin (Module.finrank ℚ F)) (Fin (Module.finrank ℚ F)) ℂ),
      (∀ i, u.IsDiff (W i) (v i).hom) → δ.1 v = κ * W.det := by
  intro F _ _ 𝔠 X L u κ hκ
  obtain ⟨h₁, h₂⟩ := GlobalTheory.TorusTransfer.tangent_bijective u X.dim
  obtain ⟨d, hdi, hd⟩ := GlobalTheory.DiagCoord.exists_diff_linear u X.rm h₁ h₂
  have hds : Function.Surjective d := fun w => by
    obtain ⟨v, hv, hw⟩ := (h₂ w).exists
    refine ⟨GlobalTheory.Serre.Lie.mk X.rm v hv, ?_⟩
    exact (h₁ _ hv).unique (hd _) hw
  let e : X.Lie ≃ₗ[ℂ] (Fin (Module.finrank ℚ F) → ℂ) := LinearEquiv.ofBijective d ⟨hdi, hds⟩
  let b : Module.Basis (Fin (Module.finrank ℚ F)) ℂ X.Lie := (Pi.basisFun ℂ _).map e.symm
  refine ⟨⟨κ • b.det, ?_⟩, fun v W hW => ?_⟩
  · rw [show κ • b.det = (Units.mk0 κ hκ : ℂˣ) • b.det from rfl, Submodule.span_singleton_group_smul_eq]
    exact (Obj.DetGen.ofBasis X b).2
  · have hv : ∀ i, d (v i) = W i := fun i => (h₁ _ (v i).isTangent).unique (hd _) (hW i)
    have hm : b.toMatrix v = W.transpose := by
      ext i j
      rw [Module.Basis.toMatrix_apply, Matrix.transpose_apply]
      rw [Module.Basis.map_repr, LinearEquiv.trans_apply, LinearEquiv.symm_symm, Pi.basisFun_repr]
      exact congrFun (hv j) i
    rw [AlternatingMap.smul_apply, Module.Basis.det_apply, hm, Matrix.det_transpose, smul_eq_mul]
end Obj
end GlobalTheory.RealMult
