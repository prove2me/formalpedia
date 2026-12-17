-- Prove2me | solution 1 for GlobalTheory.FlagZ.StepDet.gm_dual_flDet_g
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:12:25.892761+00:00
-- url     : https://prove2.me/submissions/6baed01f-1e5b-4903-9e3a-3ded3ab02a6b

import Mathlib
import Definitions.hex_d4.hex_74.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsFlagBundleRankOne
import Definitions.hex_24.hex_9e.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NormSqColGrLineOfOrthogonal
import Definitions.hex_4e.hex_39.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__RegularAlteration_b78583d90351b40e
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_16.hex_50.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ArBirational_e57ed7bed4c64c7a
import Definitions.hex_b3.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_RestrictPullbackIsoHomAppPullbackSections
import Definitions.hex_7a.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ColSec
import Definitions.hex_09.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetMetricShortExactIsometric
import Definitions.hex_ab.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NontrivialIsomClassInt
import Definitions.hex_76.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenImmersionCellFlAlt
import Definitions.hex_86.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsMinorCellMatRowsW
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_91.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TautologicalFlagDetIsometric
import Theorems.hex_ec.hex_b9.Thm_GlobalTheory_FlagZ_StepDet_top_le_fromSpecStalk
import Theorems.hex_d3.hex_8c.Thm_GlobalTheory_FlagZ_StepDet_valR_fromSpecStalk
import Theorems.hex_c3.hex_74.Thm_Formalism_L2_DIV_IsAbsIrrChar_map_inv
import Theorems.hex_66.hex_23.Thm_Formalism_L2_Host_ActsAs_snd
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_b4.hex_77.Thm_GlobalTheory_AddLaw_Proportional_symm
import Theorems.hex_f0.hex_95.Thm_GlobalTheory_Algebraise_gm_pull_g
import Theorems.hex_7e.hex_0d.Thm_GlobalTheory_ArInt_Model_IsConst_dual
import Theorems.hex_22.hex_b5.Thm_GlobalTheory_ArcQ_ThMul_trans
import Theorems.hex_3b.hex_c9.Thm_GlobalTheory_CurveDens_IsCosSq_symm
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_32.hex_9d.Thm_GlobalTheory_FlagBundle_Mat_map_inv
import Theorems.hex_df.hex_71.Thm_GlobalTheory_FlagZ_StepDet_eq_flagPt_of_le
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_4e.hex_c6.Thm_GlobalTheory_FormalValue_valR_fromSpecStalk
import Theorems.hex_e3.hex_15.Thm_GlobalTheory_FourthSide_gm_pull_g
import Theorems.hex_af.hex_16.Thm_GlobalTheory_FrameCmp_Cmp_symm
import Theorems.hex_2e.hex_5f.Thm_GlobalTheory_FrameCmp_TraitCmp_symm
import Theorems.hex_a7.hex_33.Thm_GlobalTheory_FrameGen_Rel_trans
import Theorems.hex_ab.hex_c7.Thm_GlobalTheory_FramedBaseChange_trans
import Theorems.hex_10.hex_54.Thm_GlobalTheory_GenericFreeness_HasBasisAway_trans
import Theorems.hex_f2.hex_81.Thm_GlobalTheory_GradedPieces_Diag_symm
import Theorems.hex_7b.hex_34.Thm_GlobalTheory_GradedPieces_Diag_trans
import Theorems.hex_13.hex_66.Thm_GlobalTheory_HermFrame_IsHermFrame_dual
import Theorems.hex_ea.hex_f2.Thm_GlobalTheory_HolHom_valR_appLE
import Theorems.hex_5e.hex_74.Thm_GlobalTheory_HolHom_valR_res
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_a6.hex_8d.Thm_GlobalTheory_IsoDesc_IsQuot_trans
import Theorems.hex_0b.hex_75.Thm_GlobalTheory_LieVB_IsEigenProj_dual
import Theorems.hex_8c.hex_e6.Thm_GlobalTheory_LocM_NatCorr_trans
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_0f.hex_63.Thm_GlobalTheory_QCoh_pullbackSections_res
import Theorems.hex_7e.hex_c0.Thm_GlobalTheory_QCoh_pullbackSections_smul
import Theorems.hex_25.hex_79.Thm_GlobalTheory_QCoh_pullback_map_app_pullbackSections
import Theorems.hex_0a.hex_bf.Thm_GlobalTheory_QCoh_res_pullbackSections
import Theorems.hex_4d.hex_05.Thm_GlobalTheory_Reg_CellChart_minor_map
import Theorems.hex_31.hex_a5.Thm_GlobalTheory_Reg_Reframe_trans
import Theorems.hex_13.hex_6f.Thm_GlobalTheory_RepUniq_Same_symm
import Theorems.hex_8c.hex_d8.Thm_GlobalTheory_RigidGeneric_Agr_symm
import Theorems.hex_ab.hex_8b.Thm_GlobalTheory_SS_ArcInf_Rel_symm
import Theorems.hex_86.hex_fb.Thm_GlobalTheory_SS_ArcInf_Rel_trans
import Theorems.hex_86.hex_64.Thm_GlobalTheory_SS_FrobLB_Fix_gm
import Theorems.hex_b4.hex_6b.Thm_GlobalTheory_SS_OrdMono_chart
import Theorems.hex_35.hex_8f.Thm_GlobalTheory_SS_Smoothening_Cov_trans
import Theorems.hex_45.hex_f2.Thm_GlobalTheory_SecRingIso_Corresp_symm
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_5c.hex_2d.Thm_GlobalTheory_SepPoints_SameGerms_symm
import Theorems.hex_89.hex_6c.Thm_GlobalTheory_ShFam_FinalTheorems_trans
import Theorems.hex_04.hex_63.Thm_GlobalTheory_Specialise_HasCoords_chart
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_66.hex_51.Thm_GlobalTheory_Specialise_Specializes_valR_eq
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_73.hex_34.Thm_GlobalTheory_TUniq_GeoGood_symm
import Theorems.hex_ff.hex_60.Thm_GlobalTheory_TorusConst_Glue_symm
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_6a.hex_cf.Thm_GlobalTheory_UU_TorusCompat_trans
import Theorems.hex_84.hex_6c.Thm_GlobalTheory_UU_TrivTwist_gm_pull_g
import Theorems.hex_9a.hex_8a.Thm_GlobalTheory_UnifPullRig_CompatAlong_stalk
import Theorems.hex_98.hex_ae.Thm_GlobalTheory_UnifPullRig_RigAlong_stalk
import Theorems.hex_43.hex_8b.Thm_GlobalTheory_VB_ActsThrough_dual
import Theorems.hex_e5.hex_db.Thm_GlobalTheory_VB_IsEquivariant_dual
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_83.hex_0e.Thm_GlobalTheory_Weight_IsConj_dual
import Theorems.hex_16.hex_58.Thm_GlobalTheory_Weight_IsSmooth_dual
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_ZH_CrdCalc_valR_eq
import Theorems.hex_97.hex_fb.Thm_GlobalTheory_ZH_CrdCalc_valR_res
import Theorems.hex_ab.hex_90.Thm_GlobalTheory_ZH_CrdMove_valR_appLE
import Theorems.hex_9f.hex_76.Thm_GlobalTheory_ZH_FormCount_valR_appLE
import Theorems.hex_71.hex_de.Thm_GlobalTheory_ZH_PowSec_GV_chart
import Theorems.hex_94.hex_eb.Thm_GlobalTheory_ZH_PowSec_Ratio_chart
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_76.hex_ce.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_val
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_02.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_symm
import Theorems.hex_ca.hex_71.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_trans
import Theorems.hex_99.hex_b8.Thm_ReciprocityTheory_L2DbarEstimates_I_dual


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MvPolynomial Filter Topology Formalism.BasicNotions Formalism.MainNotions Formalism.DegreeFormula GlobalTheory.FlagPoly GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.CovTop GlobalTheory.CovHt GlobalTheory.CovTest GlobalTheory.Published
open CategoryTheory AlgebraicGeometry ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArInt
open scoped Classical
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open GlobalTheory GlobalTheory.FlagZ GlobalTheory.FlagZ.StepDet
open GlobalTheory.FlagZ.TautCell
open GlobalTheory.QCoh (pullbackSections res_pullbackSections pullbackSections_res pullback_map_app_pullbackSections
  pullbackSections_smul)
open GlobalTheory.Twist (resM resM_resM app_resM resM_self resM_smul)
variable {ι : Type} [Fintype ι] {N : ℕ}
namespace GlobalTheory.FlagZ.StepDet
theorem _root_.solution (a : ι) (l : Fin (N + 1)) (w : ι → Equiv.Perm (Fin N)) (I J : Rows N l) (x : Fl ι N)
    (hx : x ∈ cellU w) (hI : x ∈ (flDet a l).dual.B.U (frameIdx Prod.fst Prod.snd (a, l) I))
    (hJ : x ∈ (flDet a l).dual.B.U (frameIdx Prod.fst Prod.snd (a, l) J)) :
    ((Fl ι N).presheaf.germ _ x hx).hom (minor (cellMat w a).1 l I) =
      (gm (𝟙 _) x _ ((flDet a l).dual.B.g (frameIdx Prod.fst Prod.snd (a, l) I)
        (frameIdx Prod.fst Prod.snd (a, l) J))).val * ((Fl ι N).presheaf.germ _ x hx).hom (minor (cellMat w a).1 l J) := by
  let π : Fl ι N ⟶ PSpace ℤ (plDim N l) := plEmb Prod.fst Prod.snd ≫ Limits.Pi.π _ (a, l)
  let p : Sp ((Fl ι N).presheaf.stalk x) ⟶ Fl ι N := (Fl ι N).fromSpecStalk x
  have hp : ⊤ ≤ p ⁻¹ᵁ cellU w := top_le_fromSpecStalk x hx
  let g : ι → GL (Fin N) ((Fl ι N).presheaf.stalk x) := fun τ =>
    Matrix.GeneralLinearGroup.map (Points.valMap p (cellU w) hp).hom (cellMat w τ)
  have e₀ : p ≫ π = ProjSpace.pt (Int.castRingHom _) (plVec (g a).1 l) (span_plVec _ _) :=
    (congrArg (· ≫ π) (eq_flagPt_of_le w p hp)).trans
      ((flagPt_plEmb_assoc _ _ g _).trans (plPt_π Prod.fst Prod.snd g (a, l)))
  have hm (K : Rows N l) : plVec (g a).1 l (rowsEquiv N l K) =
      ((Fl ι N).presheaf.germ _ x hx).hom (minor (cellMat w a).1 l K) := by
    rw [plVec_rowsEquiv, ← valR_fromSpecStalk, Points.valR_eq _ _ hp]
    exact minor_map _ _ l K
  have hI' : π x ∈ ProjSpace.chart ℤ _ (rowsEquiv N l I) := mem_pull.1 hI
  have hJ' : π x ∈ ProjSpace.chart ℤ _ (rowsEquiv N l J) := mem_pull.1 hJ
  have hIJ : x ∈ π ⁻¹ᵁ (ProjSpace.chart ℤ _ (rowsEquiv N l I) ⊓ ProjSpace.chart ℤ _ (rowsEquiv N l J)) := ⟨hI', hJ'⟩
  have hu : IsUnit (plVec (g a).1 l (rowsEquiv N l I)) :=
    (Points.le_pt_preimage_chart_iff (Int.castRingHom _) _ (span_plVec _ _) _).1
      (by rw [← e₀]; exact top_le_fromSpecStalk (U := π ⁻¹ᵁ ProjSpace.chart ℤ _ (rowsEquiv N l I)) x hI')
  have e₁ : (gm (𝟙 _ ≫ π) x _ ((ProjSpace.O1 ℤ _).g (rowsEquiv N l I) (rowsEquiv N l J))).val =
      plVec (g a).1 l (rowsEquiv N l J) * Ring.inverse (plVec (g a).1 l (rowsEquiv N l I)) := by
    rw [← Points.valR_pt_ratio (Int.castRingHom _) _ (span_plVec _ _) hu, ← e₀]
    refine (gm_val _ x _ hIJ _).trans ((valR_fromSpecStalk x hIJ _).symm.trans ?_)
    refine Eq.trans ?_ ((Points.valR_appLE p π le_rfl (top_le_fromSpecStalk x hIJ) _).trans
      (Points.valR_res (p ≫ π) inf_le_left (top_le_fromSpecStalk x hIJ) _))
    rw [← Scheme.Hom.app_eq_appLE]
    rfl
  have e₂ : gm (𝟙 _) x _ ((flDet a l).dual.B.g (frameIdx Prod.fst Prod.snd (a, l) I)
      (frameIdx Prod.fst Prod.snd (a, l) J)) =
      (gm (𝟙 _ ≫ π) x _ ((ProjSpace.O1 ℤ _).g (rowsEquiv N l I) (rowsEquiv N l J)))⁻¹ :=
    (map_inv _ _).trans (congrArg (·⁻¹) (gm_pull_g (ProjSpace.O1 ℤ _) π (𝟙 _) x _ _ hI hJ))
  rw [e₂, Units.eq_inv_mul_iff_mul_eq, e₁, ← hm, ← hm, mul_assoc, Ring.inverse_mul_cancel _ hu, mul_one]
end GlobalTheory.FlagZ.StepDet
