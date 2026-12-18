-- Prove2me | solution 1 for GlobalTheory.T.refinedSum_weight_of_size_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-18T03:08:55.10497+00:00
-- url     : https://prove2.me/submissions/d8af2754-015e-4378-a044-961aa1af44df

import Definitions.hex_44.hex_9e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_TamagawaNumberSpecialUnitary
import Definitions.hex_84.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceWeightOfDeepGood
import Definitions.hex_a2.hex_09.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_ToKnownTheoremsOf
import Definitions.hex_18.hex_72.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_RefWOfSizeOfFlatDegOfRefTheta
import Definitions.hex_73.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ReferenceWeightOfDeepGoodStatement
import Definitions.hex_10.hex_fa.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_HodgeBundleWeights_RefinedSumWeightOfSizeLe
import Theorems.hex_50.hex_cd.Thm_GlobalTheory_RefSum_refinedSum_weight_of_size
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_9e.hex_2c.Thm_Formalism_FourierDecayAlt_P_Qx6_HatData_Rep_apply
import Theorems.hex_37.hex_f3.Thm_GlobalTheory_DimPartsCompare_DimPartsAny_first


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.IndefiniteRowSideFullHecke.DifferentConjugateDefects NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.FlatTw GlobalTheory.SlopeRec GlobalTheory.CovTop GlobalTheory.BigTop GlobalTheory.RefSum
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : _root_.GlobalTheory.CovTop.PublishedHodgeBundleTheorems → DeepGood → Size → FlatDeg → RefW := by
  first | exact @_root_.GlobalTheory.RefSum.refinedSum_weight_of_size | exact _root_.GlobalTheory.RefSum.refinedSum_weight_of_size | (intros; apply _root_.GlobalTheory.RefSum.refinedSum_weight_of_size <;> assumption)
end _root_.GlobalTheory.T
