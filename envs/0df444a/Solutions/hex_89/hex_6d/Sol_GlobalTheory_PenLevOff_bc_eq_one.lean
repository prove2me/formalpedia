-- Prove2me | solution 1 for GlobalTheory.PenLevOff.bc_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-18T07:03:46.517489+00:00
-- url     : https://prove2.me/submissions/8fb9f959-edc8-49bb-adb8-206d73d9f8d5

import Mathlib
import Definitions.hex_45.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepBeforeLastEqSSucc
import Definitions.hex_4e.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TupleFreeLevelLeCompact
import Definitions.hex_62.hex_a6.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleDiscreteSeriesOfHasParam
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_OneSubIdemQMulSelf
import Definitions.hex_f4.hex_b7.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_Live
import Definitions.hex_8e.hex_2f.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_LevTrue
import Definitions.hex_9d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_StepIndexLeS
import Definitions.hex_b9.hex_05.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsContinuousLocalGLEmbeddingSplitPlace
import Definitions.hex_61.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryFiniteAdelicGroupSplitFinitePlaceSet
import Definitions.hex_80.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsGAtAllPlacesMul
import Definitions.hex_51.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryTwistLocalData
import Definitions.hex_f3.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdAtToEAfEqZero
import Definitions.hex_46.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryClassRepresentativesBijective
import Definitions.hex_97.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IdempotentMulEntryEqZeroOfCutInverse
import Definitions.hex_95.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMemberStepCharts
import Definitions.hex_0f.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbFColZeroMemMram
import Definitions.hex_39.hex_47.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsPtOfOfRat
import Definitions.hex_2e.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LevOkTwists
import Definitions.hex_e7.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ReadsUnique
import Definitions.hex_89.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryCosetRelationStatement
import Definitions.hex_ae.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LocalLevelComparisonStatement
import Definitions.hex_db.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_TrueGeometryRowStepValue
import Theorems.hex_88.hex_8f.Thm_GlobalTheory_PenLevOff_bc_congr
import Theorems.hex_e4.hex_cf.Thm_Formalism_BasicNotions_D7_NuFull_rank
import Theorems.hex_42.hex_29.Thm_Formalism_ELL_FormalGroupQuadraticJets_hv
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_15.hex_38.Thm_Formalism_IndefR_Fin_LevelGroupLemmas_Lat_mt_one
import Theorems.hex_92.hex_4b.Thm_Formalism_IndefR_LatticeTransfer_Lat_Tr_rank
import Theorems.hex_2f.hex_e0.Thm_Formalism_L2_NT_IsTeich_map_zero
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_d1.hex_bd.Thm_Formalism_L2_Th1_A_IsDer_map_one
import Theorems.hex_a5.hex_de.Thm_Formalism_L2_Th1_A_IsDer_map_sub
import Theorems.hex_23.hex_e8.Thm_Formalism_L2_Th1_C_Clo_CoeffCont_subst
import Theorems.hex_b3.hex_f3.Thm_Formalism_MainNotions_LeviCoordinates_BData_subst
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1
import Theorems.hex_f5.hex_09.Thm_GaussValuationUniqueness_sub_apply
import Theorems.hex_a1.hex_16.Thm_GlobalTheory_AdForm_CongAtIdem_finM_rfl
import Theorems.hex_87.hex_fb.Thm_GlobalTheory_AdelicLatMove_mt_one
import Theorems.hex_11.hex_08.Thm_GlobalTheory_BesselChar_mt_one
import Theorems.hex_cc.hex_0c.Thm_GlobalTheory_BesselCompare_mt_one
import Theorems.hex_7e.hex_bb.Thm_GlobalTheory_FinPlLoc_mt_one
import Theorems.hex_df.hex_42.Thm_GlobalTheory_FlagBundle_Mat_map_one
import Theorems.hex_9a.hex_d2.Thm_GlobalTheory_FrameAt_mt_one
import Theorems.hex_99.hex_29.Thm_GlobalTheory_HeckeKeep_mt_one
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at
import Theorems.hex_ba.hex_76.Thm_GlobalTheory_IndefiniteRowSideFullHecke_WordMatrixSeminorms_ThetaGrowth_at
import Theorems.hex_ff.hex_02.Thm_GlobalTheory_MixModel_mt_one
import Theorems.hex_98.hex_5f.Thm_GlobalTheory_RatSubst_mt_one
import Theorems.hex_b7.hex_52.Thm_GlobalTheory_SplitCut_mt_one
import Theorems.hex_d5.hex_7e.Thm_GlobalTheory_SplitPlace_mt_one
import Theorems.hex_ac.hex_ec.Thm_GlobalTheory_UnitSplit_mt_one
import Theorems.hex_3e.hex_f0.Thm_GlobalTheory_WeilVacMove_mt_one
import Theorems.hex_27.hex_c6.Thm_GlobalTheory_ZM_SegreCoord_bc
import Theorems.hex_ac.hex_f5.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_rank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.MixModel.mt_one



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Datum Formalism.L2.Forms MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Unf GlobalTheory.SeeSaw GlobalTheory.LocMod GlobalTheory.MiS GlobalTheory.QPl GlobalTheory.QTw GlobalTheory.AdForm GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Fam
open scoped TensorProduct Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.StepData GlobalTheory.SplitWeil
open ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.PenLevOff
open GlobalTheory.FinPl GlobalTheory.FinPl.SetCut
set_option synthInstance.maxHeartbeats 200000
variable {D : D7}
namespace GlobalTheory.PenLevOff
theorem _root_.solution (V : HSp D) {n : ℕ} (hn : V.rank = n) {P : GlobalTheory.FinPl.Pl D → Prop} {v : GlobalTheory.FinPl.Pl D} (hv : ¬ P v) {g : GA D V}
    (hg : g ∈ grpAt V P) {x : GL (Fin n) (EF D)} (hx : x.1 = finM V hn g) :
    Formalism.UG.bc (Formalism.UG.prV (E := D.host.E) v) x = 1 := by
  have h1 : (1 : GL (Fin n) (EF D)).1 = finM V hn 1 := by
    subst hn
    rw [GlobalTheory.AdForm.CongAtIdem.finM_rfl, GlobalTheory.SplitCut.mt_one, Matrix.map_one _ (map_zero _) (map_one _)]
    rfl
  rw [bc_congr V hn v hx h1 fun i j => ?_, map_one]
  have := ((mem_grpAt_iff_parts V P g).1 hg i j).2 v hv
  rw [Matrix.sub_apply, RingHom.map_sub, sub_eq_zero] at this
  rw [this, GlobalTheory.SplitCut.mt_one]
end GlobalTheory.PenLevOff
