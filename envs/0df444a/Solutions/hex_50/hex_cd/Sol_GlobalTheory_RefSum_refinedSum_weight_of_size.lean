-- Prove2me | solution 1 for GlobalTheory.RefSum.refinedSum_weight_of_size
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-18T02:44:10.820491+00:00
-- url     : https://prove2.me/submissions/366f3bcd-8d7c-4cd0-ae46-d18f1286d894

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceWeightOfDeepGood
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_18.hex_72.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_RefWOfSizeOfFlatDegOfRefTheta
import Definitions.hex_73.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceWeightOfDeepGoodStatement
import Definitions.hex_10.hex_fa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_RefinedSumWeightOfSizeLe
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9f.hex_09.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdAd_hF
import Theorems.hex_05.hex_b0.Thm_GlobalTheory_FrameBiextId_hF
import Theorems.hex_a8.hex_19.Thm_GlobalTheory_T_reference_core_of_sum_point
import Theorems.hex_ea.hex_88.Thm_GlobalTheory_T_reference_theta_of_core
import Theorems.hex_fd.hex_5f.Thm_GlobalTheory_T_sum_point_of_size
import Theorems.hex_71.hex_ae.Thm_P2M_GlobalTheory_T_refW_of_refTheta__106df3ac233d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum
open GlobalTheory GlobalTheory.RefSum
namespace GlobalTheory.RefSum
theorem _root_.solution : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → DeepGood → Size → FlatDeg → RefW :=
  fun hP _ hS hF => _root_.GlobalTheory.T.refW_of_refTheta' hP hS hF (GlobalTheory.T.reference_theta_of_core hS (GlobalTheory.T.reference_core_of_sum_point hS (GlobalTheory.T.sum_point_of_size hS)))
end GlobalTheory.RefSum
