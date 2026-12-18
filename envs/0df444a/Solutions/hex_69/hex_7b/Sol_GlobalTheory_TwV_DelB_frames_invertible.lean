-- Prove2me | solution 1 for GlobalTheory.TwV.DelB.frames_invertible
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-18T00:16:05.538736+00:00
-- url     : https://prove2.me/submissions/9f5316be-0120-413d-8fbc-3ab1d98cc171

import Mathlib
import Definitions.hex_b3.hex_55.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_Reframe
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DecompositionUnitaryMulStarEqOneStatement
import Definitions.hex_b3.hex_94.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SiteFramesAndChangedFramesInvertible
import Theorems.hex_3c.hex_b9.Thm_GlobalTheory_TwV_DelB_det_map_ringHom
import Theorems.hex_7c.hex_3d.Thm_GlobalTheory_TwV_DelB_frInv_fdOfCharts
import Theorems.hex_47.hex_8d.Thm_Formalism_ELL_FormalGroupPointsParam_Ev_mul
import Theorems.hex_9e.hex_14.Thm_Formalism_FG_InjVAux_Good_mul
import Theorems.hex_17.hex_2f.Thm_Formalism_FG_InjVAux_HasOrd_mul
import Theorems.hex_b2.hex_6e.Thm_Formalism_FG_InvIntVAux_Low_mul
import Theorems.hex_37.hex_3a.Thm_Formalism_GM_GammaExpansion_IsPD_mul
import Theorems.hex_be.hex_78.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_mul
import Theorems.hex_ca.hex_8d.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_mul
import Theorems.hex_18.hex_a4.Thm_Formalism_GM_gammaIntegralityLemmas_IsIntP_mul
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_58.hex_0f.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_CT_mul
import Theorems.hex_61.hex_81.Thm_Formalism_HermitianLattices_ExpSeriesBivariate_ExpSeriesAddition_Low_mul
import Theorems.hex_f5.hex_fa.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_A1_LeadAt_mul
import Theorems.hex_54.hex_02.Thm_Formalism_L2_Col_IntAt_mul
import Theorems.hex_20.hex_bf.Thm_Formalism_L2_Col_MapsI_mul
import Theorems.hex_05.hex_47.Thm_Formalism_L2_Host_HChar_IsUnitary_mul
import Theorems.hex_2a.hex_12.Thm_Formalism_L2_Host_HChar_LevelLe_mul
import Theorems.hex_b4.hex_c8.Thm_Formalism_L2_Host_HChar_ResEta_mul
import Theorems.hex_a8.hex_18.Thm_Formalism_L2_Host_HChar_TrivOn_mul
import Theorems.hex_e3.hex_0d.Thm_Formalism_L2_Host_HChar_UnrAt_mul
import Theorems.hex_3a.hex_97.Thm_Formalism_L2_Ker_IntOff_mul
import Theorems.hex_29.hex_1d.Thm_Formalism_L2_Ker_LLz_mul
import Theorems.hex_54.hex_d0.Thm_Formalism_L2_Ker_SNum_mul
import Theorems.hex_7b.hex_47.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_mul
import Theorems.hex_30.hex_54.Thm_Formalism_L2_Th1_E_AnaSys_Rd_mul
import Theorems.hex_13.hex_76.Thm_Formalism_L2_Th1_F_TaylorWp_T_mul
import Theorems.hex_ba.hex_3d.Thm_Formalism_LT_CoeffP_Bd_mul
import Theorems.hex_b7.hex_dd.Thm_Formalism_LT_InvIntP_Low_mul
import Theorems.hex_88.hex_3a.Thm_Formalism_LT_LTL_Cong_mul
import Theorems.hex_b2.hex_88.Thm_Formalism_LT_LTL_Near_mul
import Theorems.hex_15.hex_2b.Thm_Formalism_MainNotions_ColumnSystems_Pf_Col_HomG_mul
import Theorems.hex_d7.hex_0d.Thm_Formalism_MainNotions_ColumnSystems_Pf_HomW_mul
import Theorems.hex_00.hex_c7.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsFac_mul
import Theorems.hex_64.hex_4b.Thm_Formalism_MainNotions_ColumnSystems_Pf_IsMono_mul
import Theorems.hex_6f.hex_81.Thm_Formalism_MainNotions_ColumnSystems_Pf_TCls_mul
import Theorems.hex_bc.hex_9a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_Rep_mul
import Theorems.hex_70.hex_47.Thm_Formalism_MainNotions_GL3Columns_IsRatU_mul
import Theorems.hex_e8.hex_98.Thm_Formalism_MainNotions_G_ColumnFamilies_Oval_mul
import Theorems.hex_7e.hex_dc.Thm_Formalism_MainNotions_G_SymmetricFormBlocks_fd
import Theorems.hex_bd.hex_de.Thm_Formalism_MainNotions_LemmaBAlt_HomD_mul
import Theorems.hex_0f.hex_e3.Thm_Formalism_MainNotions_PlaneGram_Slope_mul
import Theorems.hex_0f.hex_ef.Thm_Formalism_MainNotions_Proposition5Numerics_CoefGe_mul
import Theorems.hex_fd.hex_e3.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_mul
import Theorems.hex_06.hex_3c.Thm_Formalism_MainNotions_flipOneThree_Pf_QB_CoefHom_mul
import Theorems.hex_71.hex_aa.Thm_GlobalTheory_T_decomposition_unitary_mul_star_eq_one
import Theorems.hex_aa.hex_d0.Thm_GlobalTheory_TwU_DatLoc_mul
import Theorems.hex_7d.hex_9b.Thm_PI_WADVR_Sm_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend Formalism.MainNotions Formalism.L2.Ker Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert Formalism.UG Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.Forms Formalism.L2.KerInert.SecondKernelInstances Formalism.L2.KerInert.SecondKernelSeries Formalism.L2.KerInert.QuadraticBaseChangeGL3 Formalism.L2.KerInert.SecondKernelDifference Formalism.L2.KerInert.SecondKernelHermitian GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwV.DelB TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.DelB
namespace GlobalTheory.TwV.DelB
theorem _root_.solution : AllSites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S =>
    FrInv (J.fd std) ∧ ∀ d : Dec J std, FrInv d.fd2) := by
  intro D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X _ std t J S
  have h1 : FrInv (J.fd std) := frInv_fdOfCharts _ _ _
  refine ⟨h1, fun d j La v => ?_⟩
  show IsUnit (((star (d.eM j La)).map (J.rho std v)) * (J.fd std).frM j La v).det
  rw [Matrix.det_mul, det_map_ringHom]
  exact IsUnit.mul (IsUnit.map _ (Matrix.isUnit_det_of_left_inverse (GlobalTheory.T.decomposition_unitary_mul_star_eq_one S d j La))) (h1 j La v)
end GlobalTheory.TwV.DelB
