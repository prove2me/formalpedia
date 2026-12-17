-- Prove2me | solution 1 for GlobalTheory.OneMeasureAll.oneMeasure
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T03:37:37.2615+00:00
-- url     : https://prove2.me/submissions/58442e9d-bdda-4adc-b808-633d2e37e217

import Mathlib
import Definitions.hex_a1.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MeasAtOf
import Definitions.hex_3d.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelIndexBoundOfPrintsStatement
import Definitions.hex_5e.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneLeDimAtStatement
import Definitions.hex_e0.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainMeasureNeZeroStatement
import Definitions.hex_e1.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FundamentalDomainMeasureNeTopStatement
import Definitions.hex_c1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExactRatioOfFundamentalDomainStatement
import Definitions.hex_4a.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogLowestKTypeWeylDimensionLeOfSizeBoundsStatement
import Definitions.hex_76.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogFundamentalDomainVolumeLeStatement
import Definitions.hex_c8.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogMeasureRatioLeStatement
import Definitions.hex_07.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMeasureOfPublished
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_4f.hex_8a.Thm_Formalism_L2_SG_Pf_Tau_t0
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_e6.hex_77.Thm_GlobalTheory_T_exact_ratio_of_fundamental_domain
import Theorems.hex_d8.hex_c8.Thm_GlobalTheory_T_fundamental_domain_measure_ne_top
import Theorems.hex_03.hex_b6.Thm_GlobalTheory_T_fundamental_domain_measure_ne_zero
import Theorems.hex_d5.hex_47.Thm_GlobalTheory_T_level_index_bound_of_classicalTheorems
import Theorems.hex_a1.hex_2d.Thm_GlobalTheory_T_log_fundamental_domain_volume_le
import Theorems.hex_d2.hex_57.Thm_GlobalTheory_T_log_lowestKTypeWeylDimension_le_of_sizeBounds
import Theorems.hex_df.hex_bd.Thm_GlobalTheory_T_log_measure_ratio_le
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_9b.hex_5c.Thm_P2M_GlobalTheory_T_one_le_dimAt__77561fbd5bc8


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2 Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Pj Formalism.IndefR.Links Formalism.IndefR.FWT
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.AllWt GlobalTheory.CompHt GlobalTheory.BigTop GlobalTheory.CovTop GlobalTheory.CovTop.MeasRd
open Formalism.MainNotions
open MeasureTheory Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.IndefR.Mult Formalism.BasicNotions.TH Formalism.L2.Theta
open GlobalTheory GlobalTheory.OneMeasureAll
namespace GlobalTheory.OneMeasureAll
theorem _root_.solution : Hypotheses2 → ∀ D : D7, GlobalTheory.IndefiniteRowSideFullHecke.OneMeasureSizes.OneMeasure D := by
  intro hP D Tu C t0 hC i P
  refine ⟨GlobalTheory.T.level_index_bound_of_classicalTheorems hP D Tu C t0 hC i P, fun τ => GlobalTheory.T.one_le_dimAt' D i τ, fun μ 𝓕 hF =>
    ⟨GlobalTheory.T.fundamental_domain_measure_ne_zero hP D Tu C t0 hC i P μ 𝓕 hF, GlobalTheory.T.fundamental_domain_measure_ne_top hP D Tu C t0 hC i P μ 𝓕 hF,
      GlobalTheory.T.exact_ratio_of_fundamental_domain hP D Tu C t0 hC i P μ 𝓕 hF, fun L hL =>
        ⟨fun τ => GlobalTheory.T.log_lowestKTypeWeylDimension_le_of_sizeBounds D i L hL τ, GlobalTheory.T.log_fundamental_domain_volume_le hP D Tu C t0 hC i P μ 𝓕 hF L hL,
          GlobalTheory.T.log_measure_ratio_le hP D Tu C t0 hC i P μ 𝓕 hF L hL⟩⟩⟩
end GlobalTheory.OneMeasureAll
