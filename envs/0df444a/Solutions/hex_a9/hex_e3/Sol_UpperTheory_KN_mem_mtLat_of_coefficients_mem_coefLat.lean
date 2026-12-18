-- Prove2me | solution 1 for UpperTheory.KN.mem_mtLat_of_coefficients_mem_coefLat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-18T11:40:53.945361+00:00
-- url     : https://prove2.me/submissions/8b3e8085-77e2-41f8-8fca-429d25140ddb

import Mathlib
import Definitions.hex_9a.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_FockOfApply
import Definitions.hex_09.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LevelTwistCharacterMemCoefficientIntegersStatement
import Definitions.hex_4c.hex_8a.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_LevEnvLevelSubgroupLeLevJAndCharacterEq
import Definitions.hex_dc.hex_fe.Def_Development_AutomorphicArithmetic_CyclotomicBounds_DeRhamLattices_MemMtLatOfCoefficientsMemCoefLat
import Theorems.hex_99.hex_05.Thm_Formalism_BasicNotions_D7_NuFull_good
import Theorems.hex_23.hex_42.Thm_Formalism_BasicNotions_D7_RRFull_good
import Theorems.hex_e9.hex_cf.Thm_Formalism_BasicNotions_Loc_GoodCoef_good
import Theorems.hex_95.hex_d0.Thm_Formalism_CyclotomicNorms_Sqf_geo
import Theorems.hex_20.hex_60.Thm_Formalism_FourierDecayAlt_P_HermitianFormNormLemmas_D3_hk
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_e6.hex_c3.Thm_Formalism_FourierDecayAlt_P_Mx6_PC_IsPolyS_id
import Theorems.hex_c6.hex_13.Thm_Formalism_FourierDecayAlt_P_OneLevelCoefficients_X0
import Theorems.hex_d6.hex_43.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_good
import Theorems.hex_79.hex_62.Thm_Formalism_FourierDecayAlt_P_RecText_geo
import Theorems.hex_6c.hex_18.Thm_Formalism_FourierDecayAlt_P_StabilizerDisintegration_OD_good
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_4b.hex_6a.Thm_Formalism_IndefR_Cx_CxCore_h2
import Theorems.hex_df.hex_eb.Thm_Formalism_IndefR_FWT_embV_spec
import Theorems.hex_1b.hex_17.Thm_Formalism_L2_Col_GFamS_PosH_good
import Theorems.hex_8c.hex_d7.Thm_Formalism_L2_Col_GFam_PosH_good
import Theorems.hex_ee.hex_55.Thm_Formalism_L2_Col_GSD_PosH_good
import Theorems.hex_9d.hex_ee.Thm_Formalism_L2_DIV_IsBaseChar_good
import Theorems.hex_f5.hex_d9.Thm_Formalism_L2_DIV_Tup_good
import Theorems.hex_54.hex_a6.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_good
import Theorems.hex_69.hex_1c.Thm_Formalism_L2_Host_Frame_exists
import Theorems.hex_e8.hex_68.Thm_Formalism_L2_Host_HostTied_exists
import Theorems.hex_10.hex_15.Thm_Formalism_L2_SG_Pf_unitaryCongruence_pres
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_10.hex_ec.Thm_Formalism_L2_Th1_E_AnaSys_Rd_id
import Theorems.hex_3d.hex_1c.Thm_Formalism_L2_Th1_F_TaylorWp_T_id
import Theorems.hex_a6.hex_15.Thm_Formalism_MainNotions_LatticeVariant_Pack_good
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_cd.hex_83.Thm_Formalism_MainNotions_OnePlaceEstimates_GridOK_exists
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_13.hex_10.Thm_Formalism_NormUnitaryCountingLemmas_Final_h2
import Theorems.hex_98.hex_ca.Thm_Formalism_SLP_P_base
import Theorems.hex_22.hex_a2.Thm_Formalism_TruncatedSeriesCounting_TruncatedSeriesCountingIdentities_DetPolyCore_base
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_5e.hex_7b.Thm_GlobalTheory_ActValues_good
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_80.hex_bf.Thm_GlobalTheory_EX_SpaceAt_base
import Theorems.hex_66.hex_09.Thm_GlobalTheory_EX_TieCore_base
import Theorems.hex_2c.hex_75.Thm_GlobalTheory_Ex_FamVal_good
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_Ex_GtValues_good
import Theorems.hex_ae.hex_ce.Thm_GlobalTheory_Ex_ThetaSeries_good
import Theorems.hex_5e.hex_87.Thm_GlobalTheory_ExportSeries_Base_act_mem_coefLat
import Theorems.hex_65.hex_d2.Thm_GlobalTheory_ExportSeries_Base_mem_St_of_mem_levJ
import Theorems.hex_7e.hex_53.Thm_GlobalTheory_ExportSeries_Base_mem_formsC
import Theorems.hex_3e.hex_fd.Thm_GlobalTheory_ExportSeries_Base_mem_mtLat
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_Fc_Built_intro
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_96.hex_e8.Thm_GlobalTheory_GLm_MirSum_base
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_85.hex_08.Thm_GlobalTheory_IsoValConst_good
import Theorems.hex_19.hex_08.Thm_GlobalTheory_PerfectPairing_Val_exists
import Theorems.hex_15.hex_de.Thm_GlobalTheory_PtTie_PtTieF_base
import Theorems.hex_56.hex_45.Thm_GlobalTheory_PtTie_SecTieF_base
import Theorems.hex_61.hex_a1.Thm_GlobalTheory_RealWeil_Sm_good
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_SS_FrobLB_Fix_id
import Theorems.hex_48.hex_d1.Thm_GlobalTheory_SW_HeckeId_Hyp_smul_mem
import Theorems.hex_7e.hex_62.Thm_GlobalTheory_SecRingIso_FnCorresp_exists
import Theorems.hex_6c.hex_56.Thm_GlobalTheory_SemicharIndep_smul_mem
import Theorems.hex_68.hex_62.Thm_GlobalTheory_SeriesTie_IsRatScalar_intro
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_cb.hex_55.Thm_GlobalTheory_ShFam_FinalTheorems_geo
import Theorems.hex_d8.hex_5f.Thm_GlobalTheory_SplitPlace_smul_mem
import Theorems.hex_10.hex_d7.Thm_GlobalTheory_Svd_StdTie_intro
import Theorems.hex_59.hex_f2.Thm_GlobalTheory_T_level_twist_character_mem_coefficientIntegers
import Theorems.hex_4c.hex_4a.Thm_GlobalTheory_ThetaAffineGlue_IsMap_id
import Theorems.hex_2a.hex_f1.Thm_GlobalTheory_ThetaInValues_good
import Theorems.hex_73.hex_9d.Thm_GlobalTheory_TwistChoice_SameExport_good
import Theorems.hex_0f.hex_af.Thm_GlobalTheory_ValuesPullIso_good
import Theorems.hex_f3.hex_f9.Thm_GlobalTheory_ZH_RatModel_IsHom_comp_id
import Theorems.hex_48.hex_b4.Thm_GlobalTheory_ZH_SecValue_ValM_exists
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy
import Theorems.hex_3f.hex_55.Thm_UpperTheory_KN_levEnv_level_subgroup_le_levJ_and_character_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.FWT IsDedekindDomain NumberField Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.ExportSeries GlobalTheory.SeriesTie GlobalTheory.TwInputs GlobalTheory.ConjTwist GlobalTheory.ChoiceRead
open Formalism.MainNotions.IntegralHeckeForms (TwOK ClsQ)
open Formalism.L2.Host (embLL0)
open Formalism.IndefR.RecTie (Used0)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000
open GlobalTheory.PlaceRead
open GlobalTheory.HeightCounting.Up (PrN)
namespace _root_.UpperTheory.KN
theorem _root_.solution :
    ∀ (D : D7) (X : RealSide D) (X0 : BaseLevelRowSide D) (Y : GlobalTheory.Mem.R3.Read (A3 := X.A3) X.R.toRealDat X.F.lv2 X0) (S : NX.RatDat D.ntw) (YS : NX.NExpRealS X.R X.cG S) (Z : ExportTie YS X.geo.v₀) (c : NChoice D) (w : D.what₂.places.Pl) (j : Fin D.R.m) (H : AtPlace Y Z c w j),
      ∀ ι : KE c w →+* ℂ, (∀ x, ι (c.embW w x) = D.what₂.embLL x) →
      ∀ F ∈ (baseOf Z c w j).formsC (twVia Z.ρ ι), (∀ a, F ((X.R.B.L j (Y.tupT (D.what₂.muTw w))).pres.y a) ∈ (baseOf Z c w j).coefLat D.what₂.embLL (labLL D) (intLL D) ((X.R.B.L j (Y.tupT (D.what₂.muTw w))).pres.y a)) →
      F ∈ (baseOf Z c w j).mtLat D.what₂.embLL (labLL D) (intLL D) (twVia Z.ρ ι) := by
  intro D X X0 Y S YS Z c w j H ι hι F hF hy
  have hB := Z.good.base (c.twI w) j (c.sd w)
  have hc : IsCoefRing D.what₂.embLL (labLL D) (intLL D) :=
    ⟨fun τ => FWT.embV_spec (RingHom.id _) D.what₂.embLL (RingHom.comp_id _) τ, fun a => ⟨a, rfl⟩⟩
  refine (Base.mem_mtLat _ _ _ _).2 ⟨hF, fun h => ?_⟩
  obtain ⟨a, γ, k, e⟩ := ((X.R.B.L j (Y.tupT (D.what₂.muTw w))).pres.reps h).exists
  obtain ⟨hk, -⟩ := UpperTheory.KN.levEnv_level_subgroup_le_levJ_and_character_eq D X X0 Y S YS Z c w j H ι hι k
  have h1 := ((Base.mem_formsC _).1 hF).2 γ ((X.R.B.L j (Y.tupT (D.what₂.muTw w))).pres.y a) ⟨k, hk⟩
  have h2 := Base.act_mem_coefLat hB.frame hc γ _ k (Base.mem_St_of_mem_levJ hk) (hy a)
  have h3 := GlobalTheory.T.level_twist_character_mem_coefficientIntegers D X X0 Y S YS Z c w j H ι hι ⟨k, hk⟩
  have h4 := Submodule.smul_mem _ (⟨_, h3⟩ : intLL D) h2
  subst e
  exact h1 ▸ h4
end _root_.UpperTheory.KN
