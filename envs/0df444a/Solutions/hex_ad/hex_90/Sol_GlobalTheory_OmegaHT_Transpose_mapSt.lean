-- Prove2me | solution 1 for GlobalTheory.OmegaHT.Transpose.mapSt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-18T01:23:57.128326+00:00
-- url     : https://prove2.me/submissions/5b43dafb-682e-43e9-83f4-8781fdc199b7

import Mathlib
import Definitions.hex_b1.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CutsSecOfIsLat
import Definitions.hex_21.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeUniquenessOfCovering
import Definitions.hex_c9.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TangentSectionsFormFrame
import Definitions.hex_b1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OmegaMapStatement
import Theorems.hex_0b.hex_ea.Thm_GlobalTheory_OmegaHT_Transpose_exists_hom
import Theorems.hex_ca.hex_43.Thm_GlobalTheory_OmegaHT_Transpose_lin_eq_sum
import Theorems.hex_62.hex_8e.Thm_GlobalTheory_OmegaHT_Transpose_exists_local
import Theorems.hex_3e.hex_33.Thm_GlobalTheory_OmegaHT_Transpose_app_eq
import Theorems.hex_c0.hex_5d.Thm_GlobalTheory_OmegaHT_Transpose_coef_eig
import Theorems.hex_e4.hex_14.Thm_GlobalTheory_OmegaHT_Transpose_norm_le
import Theorems.hex_ee.hex_b2.Thm_Formalism_IndefR_FWT_exists_ext
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_99.hex_36.Thm_GlobalTheory_AlgGroup_exists_hom
import Theorems.hex_0d.hex_cc.Thm_GlobalTheory_AnalyticHom_exists_hom
import Theorems.hex_ea.hex_ba.Thm_GlobalTheory_ArcPointDescent_exists_ext
import Theorems.hex_35.hex_54.Thm_GlobalTheory_Cartier_SecMaps_eq
import Theorems.hex_9c.hex_c9.Thm_GlobalTheory_ChainPts_LatUniq_coef_mul
import Theorems.hex_d0.hex_72.Thm_GlobalTheory_ChainPts_LatUniq_exists_ev
import Theorems.hex_bd.hex_08.Thm_GlobalTheory_ChainPts_LatUniq_exists_ext
import Theorems.hex_12.hex_b1.Thm_GlobalTheory_ChainPts_LatUniq_exists_frames
import Theorems.hex_7b.hex_a6.Thm_GlobalTheory_ChainPts_LatUniq_exists_hom
import Theorems.hex_c8.hex_3c.Thm_GlobalTheory_ChainPts_LatUniq_exists_local
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_ChainPts_LatUniq_norm_le
import Theorems.hex_aa.hex_a1.Thm_GlobalTheory_ChainPts_LatUniq_resM_inj
import Theorems.hex_92.hex_1f.Thm_GlobalTheory_CharTransport_exists_hom
import Theorems.hex_38.hex_09.Thm_GlobalTheory_ChartFrames_exists_frames
import Theorems.hex_93.hex_4e.Thm_GlobalTheory_CoverGlue_exists_hom
import Theorems.hex_a5.hex_46.Thm_GlobalTheory_Ex_AbPartIso_Carries_eq
import Theorems.hex_d2.hex_4a.Thm_GlobalTheory_Ex_IntVal_exists_ext
import Theorems.hex_53.hex_bc.Thm_GlobalTheory_Ex_UnitNorm_exists_ext
import Theorems.hex_ba.hex_99.Thm_GlobalTheory_Ex_UnitVal_exists_ext
import Theorems.hex_24.hex_f0.Thm_GlobalTheory_FormPoly_exists_ev
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_75.hex_6f.Thm_GlobalTheory_FrameFinite_exists_frames
import Theorems.hex_96.hex_44.Thm_GlobalTheory_FunDescent_exists_hom
import Theorems.hex_9b.hex_dc.Thm_GlobalTheory_GaugeHom_exists_hom
import Theorems.hex_ef.hex_2c.Thm_GlobalTheory_GenScheme_exists_hom
import Theorems.hex_02.hex_2f.Thm_GlobalTheory_GenSpread_exists_hom
import Theorems.hex_25.hex_2e.Thm_GlobalTheory_GeneratorLaw_exists_hom
import Theorems.hex_0f.hex_37.Thm_GlobalTheory_HTLine_Dvd_exists_local
import Theorems.hex_32.hex_01.Thm_GlobalTheory_InfAdeleCM_exists_hom
import Theorems.hex_14.hex_c6.Thm_GlobalTheory_KS_EndClass_app_eq
import Theorems.hex_67.hex_d1.Thm_GlobalTheory_KS_PtDual_exists_ev
import Theorems.hex_e1.hex_bb.Thm_GlobalTheory_KernelYoneda_exists_hom
import Theorems.hex_e1.hex_91.Thm_GlobalTheory_MapToProj_exists_local
import Theorems.hex_3c.hex_e6.Thm_GlobalTheory_MatchCoord_MeetsOpens_exists_hom
import Theorems.hex_53.hex_1b.Thm_GlobalTheory_MatchParts_norm_le
import Theorems.hex_6a.hex_02.Thm_GlobalTheory_ModelSum_UnionAmple_Part_exists_local
import Theorems.hex_1c.hex_05.Thm_GlobalTheory_NormGlue_exists_ext
import Theorems.hex_fc.hex_0b.Thm_GlobalTheory_OneBasis_UnitGen_exists_hom
import Theorems.hex_bf.hex_d5.Thm_GlobalTheory_PairingFibre_exists_hom
import Theorems.hex_93.hex_f8.Thm_GlobalTheory_PeriodOnto_exists_frames
import Theorems.hex_75.hex_fc.Thm_GlobalTheory_PolyNorm_exists_ext
import Theorems.hex_b6.hex_e6.Thm_GlobalTheory_Reg_LiftUnique_exists_hom
import Theorems.hex_b3.hex_78.Thm_GlobalTheory_RepUniq_exists_hom
import Theorems.hex_d8.hex_04.Thm_GlobalTheory_SS_Dil_exists_ext
import Theorems.hex_5b.hex_2b.Thm_GlobalTheory_SS_PlacesExt_exists_ext
import Theorems.hex_f2.hex_f8.Thm_GlobalTheory_SS_PlacesExt_exists_local
import Theorems.hex_df.hex_e1.Thm_GlobalTheory_SchemeHomsFromPoints_exists_hom
import Theorems.hex_27.hex_38.Thm_GlobalTheory_SchemeHomsFromPoints_exists_local
import Theorems.hex_bd.hex_46.Thm_GlobalTheory_SecRingIso_exists_hom
import Theorems.hex_5b.hex_37.Thm_GlobalTheory_SectionsProduct_exists_sec_of_cover
import Theorems.hex_51.hex_0e.Thm_GlobalTheory_ShFam_Pad_GenId_exists_chart_of_maximal
import Theorems.hex_f4.hex_86.Thm_GlobalTheory_TestPts_exists_chart_of_maximal
import Theorems.hex_47.hex_39.Thm_GlobalTheory_TestPts_exists_special_V
import Theorems.hex_bc.hex_0c.Thm_GlobalTheory_TorsionZero_exists_ev
import Theorems.hex_de.hex_2c.Thm_GlobalTheory_TripleExt_exists_hom
import Theorems.hex_09.hex_09.Thm_GlobalTheory_TwistLoc_exists_sec_of_cover
import Theorems.hex_46.hex_d8.Thm_GlobalTheory_Twist_app_resM
import Theorems.hex_c6.hex_de.Thm_GlobalTheory_Twist_exists_sec_of_cover
import Theorems.hex_94.hex_30.Thm_GlobalTheory_Twist_sec_ext_of_cover
import Theorems.hex_0d.hex_69.Thm_GlobalTheory_UT_SmallPoint_exists_ev
import Theorems.hex_9b.hex_25.Thm_GlobalTheory_UU_FormalTorusPts_exists_hom
import Theorems.hex_ba.hex_cf.Thm_GlobalTheory_UU_Transl_exists_frames
import Theorems.hex_3f.hex_0b.Thm_GlobalTheory_UnifPoint_exists_hom
import Theorems.hex_61.hex_45.Thm_GlobalTheory_UnitTheta_norm_le
import Theorems.hex_b2.hex_8f.Thm_GlobalTheory_ValuesExist_exists_ext
import Theorems.hex_09.hex_c9.Thm_GlobalTheory_ZH_ClosedImm_Alone_eq
import Theorems.hex_e3.hex_4d.Thm_GlobalTheory_ZH_FibTorus_OnlyShort_eq
import Theorems.hex_c7.hex_95.Thm_GlobalTheory_ZH_GeoModel_exists_ext
import Theorems.hex_ff.hex_64.Thm_GlobalTheory_ZH_GradedCharts_exists_hom
import Theorems.hex_35.hex_69.Thm_GlobalTheory_ZH_IsoCone_exists_hom
import Theorems.hex_4e.hex_30.Thm_GlobalTheory_ZH_PowSec_exists_local
import Theorems.hex_2a.hex_3e.Thm_GlobalTheory_ZM_OpenFamily_Covered_exists_local
import Theorems.hex_3e.hex_3f.Thm_ReciprocityTheory_ChartRestriction_G_PullbackSections_TCPf_IsTayF_eq
import Theorems.hex_02.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_Sh_PTAgree_eq
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.DV Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory.QCoh GlobalTheory.CechPic GlobalTheory.Vert GlobalTheory.LocM GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.MixedLocalChains GlobalTheory.BundleChernComparison GlobalTheory.ChainPts
open GlobalTheory.Twist (resM resM_resM resM_self resM_smul app_resM sec_ext_of_cover exists_sec_of_cover)
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.ChainPts.LatUniq (resM_inj coef_mul exists_frames exists_ext exists_ev)
open GlobalTheory GlobalTheory.OmegaHT GlobalTheory.OmegaHT.Transpose
namespace GlobalTheory.OmegaHT.Transpose
theorem _root_.solution : MapSt := by
  intro E _ _ _ H Dw Xo p W Y i₀ Z hp hW _ B hN h hopn r x hx b b' F F' s s' vF vF' hF hF' g c hop
  obtain ⟨a₀, ha₀⟩ := GlobalTheory.TestPts.exists_chart_of_maximal h hopn (η := genericPoint B.X) fun y hy =>
    (hy.antisymm ((genericPoint_spec B.X).specializes (Set.mem_univ y))).eq
  have ha : ((h ⁻¹ᵁ (Z.U a₀).1 : B.X.Opens) : Set B.X).Nonempty := ⟨_, ha₀⟩
  obtain ⟨u, hu⟩ := exists_hom vF' ha (hF.frame a₀) (fun i => eig h g c a₀ (x i) • s' a₀ i) fun z => by
    obtain ⟨z₀, hz, hz₀⟩ := GlobalTheory.TestPts.exists_special_V hp hW B z
    obtain ⟨V, e, e', hxV, he, he'⟩ := exists_frames vF vF' z₀
    obtain ⟨V', e₂, t, k₁, k₂⟩ := exists_local he (hF.frame a₀) hxV _
      (lin_eq_sum he he' (hF.frame a₀) (hF'.frame a₀) fun i => eig h g c a₀ (x i)) fun j l =>
      exists_ext hp hW hN h ha (U := V) _
        (fun y w k₁ k₂ k₃ => norm_le hF hF' g c a₀ he he' j l y w k₁ k₂ k₃ (hop y w k₁)) hxV hz₀
    exact ⟨V', e₂, t, hz.mem_open V'.isOpen k₁, k₂⟩
  exact ⟨u, fun a i => app_eq vF' ha (hF.frame a) (hF'.frame a) (hF.frame a₀) (hF'.frame a₀)
    (d := fun i => eig h g c a (x i)) hu (coef_eig hopn hx hF hF' g c a a₀) i⟩
end GlobalTheory.OmegaHT.Transpose
