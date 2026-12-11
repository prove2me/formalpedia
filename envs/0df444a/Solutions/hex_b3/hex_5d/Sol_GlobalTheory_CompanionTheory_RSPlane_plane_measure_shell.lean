-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RSPlane.plane_measure_shell
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-11T05:01:14.881656+00:00
-- url     : https://prove2.me/submissions/32eae3e5-680b-45e4-a54c-07287e58f6e7

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_c3.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCompSymm
import Definitions.hex_5d.hex_c6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RankinSelbergFifthOfSecond
import Theorems.hex_2c.hex_92.Thm_GlobalTheory_CompanionTheory_RSPlane_ball_anti
import Theorems.hex_a2.hex_3d.Thm_GlobalTheory_CompanionTheory_RSPlane_measurableSet_ball
import Theorems.hex_ac.hex_f9.Thm_GlobalTheory_CompanionTheory_RSPlane_plane_measure_isAddHaar
import Theorems.hex_f3.hex_90.Thm_GlobalTheory_CompanionTheory_RSPlane_plane_measure_ball
import Theorems.hex_5c.hex_2b.Thm_GlobalTheory_CompanionTheory_RSPlane_uu_succ
import Theorems.hex_28.hex_7e.Thm_Formalism_FourierDecayAlt_P_EtaleIntegralityFacts_DB_congr
import Theorems.hex_06.hex_28.Thm_Formalism_FourierDecayAlt_P_MAx1_D7_IsPoly_congr
import Theorems.hex_28.hex_d5.Thm_Formalism_FourierDecayAlt_P_Mx5_Lead_congr
import Theorems.hex_74.hex_d0.Thm_Formalism_FourierDecayAlt_P_Mx7_IsPoly_congr
import Theorems.hex_60.hex_0d.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyAt_congr
import Theorems.hex_e6.hex_05.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_congr
import Theorems.hex_d9.hex_23.Thm_Formalism_FourierDecayAlt_P_Qx7_WD_congr
import Theorems.hex_8e.hex_00.Thm_Formalism_MainNotions_LowestKTypeMultiplicity_Smooth2_congr
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_9f.hex_14.Thm_GlobalTheory_FinWeilO_XF_coe_sub
import Theorems.hex_04.hex_8f.Thm_GlobalTheory_HasQExpansion_congr
import Theorems.hex_18.hex_86.Thm_GlobalTheory_JetConj_JetRel_congr
import Theorems.hex_92.hex_01.Thm_GlobalTheory_LFun_Converges_congr
import Theorems.hex_5a.hex_d8.Thm_GlobalTheory_PairingLevels_Rep_congr
import Theorems.hex_a2.hex_e9.Thm_GlobalTheory_StdFrames_LeAt_congr
import Theorems.hex_5c.hex_68.Thm_GlobalTheory_WeilMul_CommV_congr
import Theorems.hex_24.hex_4b.Thm_P2M_Formalism_BasicNotions_Examples__Tame_Near_congr_94ffc6fcca87
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_96.hex_23.Thm_ReciprocityTheory_ChartRestriction_G_H1_SquareUnits_UnitAt_congr
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Filter Topology
open GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GLnLocal (integralGL)
open ValuativeRel
open scoped ValuativeRel ENNReal NNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RSPlane
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.RSPlane
theorem _root_.solution {ψ : AddChar F Circle} (hψ : Ad3.IsStd ψ) (n : ℤ) :
    Ad3.R.m2 ψ (shell F n) = ((cc F * uu F n ^ 2 : ℝ≥0) : ℝ≥0∞) := by
  have := plane_measure_isAddHaar ψ
  rw [shell, measure_diff (ball_anti (by omega)) (measurableSet_ball _).nullMeasurableSet
    (by rw [plane_measure_ball hψ]; exact ENNReal.coe_ne_top), plane_measure_ball hψ, plane_measure_ball hψ, uu_succ, ← ENNReal.coe_sub]
  congr 1
  rw [cc, tsub_mul, one_mul, mul_pow, mul_comm]
end GlobalTheory.CompanionTheory.RSPlane
