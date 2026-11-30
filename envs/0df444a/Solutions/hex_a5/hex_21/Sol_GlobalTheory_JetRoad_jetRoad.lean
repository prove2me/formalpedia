-- Prove2me | solution 1 for GlobalTheory.JetRoad.jetRoad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:05:40.933085+00:00
-- url     : https://prove2.me/submissions/507578cb-d9ce-4240-a919-f840f60a9841

import Mathlib
import Definitions.hex_c5.hex_86.Def_Development_AbelianVarietyTheory_Definitions_TwoChartAtlas_TwoChartSt
import Definitions.hex_02.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_ChartChg
import Definitions.hex_cf.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ActStOf
import Definitions.hex_6e.hex_63.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_GermEvalOneStandardPointSelf
import Definitions.hex_76.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsGoodConst
import Definitions.hex_a6.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_CanonGaugeIndependenceAll
import Definitions.hex_40.hex_45.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TopLePreimageWchart
import Definitions.hex_b2.hex_01.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_EvalStandardPointsThree
import Definitions.hex_61.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RelatedMap
import Definitions.hex_c1.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsToJetEq
import Definitions.hex_70.hex_73.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_AddOfPtPt
import Definitions.hex_8b.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ToJetOneEqSum
import Definitions.hex_7d.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RepJetAugCompTrunc
import Definitions.hex_89.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosatiCubicalAdditive
import Definitions.hex_de.hex_52.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosatiGenOneMulStar
import Definitions.hex_12.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExUniqueSer
import Definitions.hex_c9.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_IsNilpotentOfMemKerJetTruncR
import Definitions.hex_1c.hex_78.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_TwoChartAddOfPtPt
import Definitions.hex_ca.hex_22.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ValSerGermFnVal
import Definitions.hex_fa.hex_05.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_ExistsFormalBiextMap
import Definitions.hex_e2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_FormalGroupCharts_RosIdSt
import Theorems.hex_b8.hex_32.Thm_GlobalTheory_JetRoad_rosIdSt
import Theorems.hex_56.hex_1f.Thm_GlobalTheory_ChartAction_actSt_of
import Theorems.hex_a8.hex_5e.Thm_GlobalTheory_ChartBaseChange_chartBaseChange
import Theorems.hex_a5.hex_15.Thm_GlobalTheory_GermExist_germ_exists_unique
import Theorems.hex_35.hex_9d.Thm_GlobalTheory_JetMap_mapSt_and_dLinSt
import Theorems.hex_3b.hex_5b.Thm_GlobalTheory_JetSer_FBOf_fbOf
import Theorems.hex_89.hex_9d.Thm_GlobalTheory_JetSer_FrameChange_hMul
import Theorems.hex_8c.hex_6b.Thm_GlobalTheory_JetSer_IntTrans_intTrans
import Theorems.hex_f2.hex_73.Thm_GlobalTheory_JetSer_jetAlg
import Theorems.hex_8d.hex_b6.Thm_GlobalTheory_JetSer_lawSt_of
import Theorems.hex_de.hex_e1.Thm_GlobalTheory_JetSer_repSt_of_jetAlgSt
import Theorems.hex_cd.hex_64.Thm_GlobalTheory_JetSer_serEx
import Theorems.hex_fa.hex_f3.Thm_GlobalTheory_JetSer_serSt_of_jetAlgSt
import Theorems.hex_8b.hex_e8.Thm_GlobalTheory_JetSer_twoChart_of_rep_map
import Theorems.hex_b7.hex_87.Thm_GlobalTheory_JetSer_valSer
import Theorems.hex_21.hex_03.Thm_GlobalTheory_canonGauge_independence_all
import Theorems.hex_8b.hex_45.Thm_GlobalTheory_exists_formalBiext_map


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ ReciprocityTheory.ChartRestriction.G.TB GlobalTheory.JetSer
open GlobalTheory GlobalTheory.JetRoad
namespace GlobalTheory.JetRoad
theorem _root_.solution : JetAlgSt ∧ RepSt ∧ LawSt ∧ MapSt ∧ DLinSt ∧ ActSt ∧ TwoChartSt ∧ SerSt ∧
    SerExSt ∧ FBOfSt ∧ HMulSt ∧ GermExSt ∧ IntTransSt ∧ ChartBCSt := by
  have hJ : JetAlgSt := jetAlg
  have hR : RepSt := repSt_of_jetAlgSt hJ
  have hL : LawSt := lawSt_of hJ hR
  have hM : MapSt := (GlobalTheory.JetMap.mapSt_and_dLinSt hJ hR).1
  have hD : DLinSt := (GlobalTheory.JetMap.mapSt_and_dLinSt hJ hR).2
  have hA : ActSt := GlobalTheory.ChartAction.actSt_of hJ hR hM
  have hT : TwoChartSt := twoChart_of_rep_map hJ hR hM
  have hS : SerSt := serSt_of_jetAlgSt hJ
  have hE : SerExSt := serEx hJ hR hS
  exact ⟨hJ, hR, hL, hM, hD, hA, hT, hS, hE,
    FBOf.fbOf hJ hR hL hM hA hS hE valSer rosIdSt,
    FrameChange.hMul hJ hR hT hS hE,
    GlobalTheory.GermExist.germ_exists_unique hJ hR hS hE,
    IntTrans.intTrans GlobalTheory.canonGauge_independence_all.2.2.2 GlobalTheory.exists_formalBiext_map,
    GlobalTheory.ChartBaseChange.chartBaseChange hJ hS⟩
end GlobalTheory.JetRoad
