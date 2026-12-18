-- Prove2me | solution 1 for GlobalTheory.Pdv.duty_of_std
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-17T21:41:08.027682+00:00
-- url     : https://prove2.me/submissions/5e31c6c4-723e-4fd9-acd8-e9765bd0e37b

import Definitions.hex_81.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsEntC
import Definitions.hex_eb.hex_35.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ColumnSidePropertiesTrueColumnsStatement
import Definitions.hex_55.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StandardKernelDataWithStandardReadersStatement
import Definitions.hex_8d.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CoefficientFieldConditionOfStandardKernelCompariStatement
import Definitions.hex_1a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueChainComplexFormsStabiliserLawStatement
import Definitions.hex_f1.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TrueChainStabilisersEqStandardReaderPointsStatement
import Definitions.hex_22.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ColNorm
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_93.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FixedVectorEqOfStandardData
import Definitions.hex_42.hex_1c.Def_Formalism_LocalToGlobal_KernelLattices_TopPin
import Definitions.hex_23.hex_95.Def_Formalism_LocalToGlobal_KernelLattices_InterlaceAll
import Definitions.hex_a6.hex_ce.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_JetsInIffStepField
import Definitions.hex_b4.hex_67.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ConditionsAtStandardKernelComparisonTrueColumns
import Theorems.hex_3b.hex_ae.Thm_GlobalTheory_T_coefficientFieldCondition_of_standardKernelComparison
import Theorems.hex_f4.hex_b9.Thm_GlobalTheory_T_columnSide_properties_trueColumns
import Theorems.hex_78.hex_c5.Thm_GlobalTheory_T_standardKernelData_with_standardBaseLevels
import Theorems.hex_3d.hex_d2.Thm_GlobalTheory_T_trueChain_complexForms_stabiliser_law
import Theorems.hex_e9.hex_1f.Thm_GlobalTheory_T_trueChain_stabilizers_eq_standardBaseLevel_points


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV Formalism.L2.Ker Formalism.UG Formalism.L2.Forms GlobalTheory.Mem GlobalTheory.Mem.Chr GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC Matrix
attribute [local instance] GlobalTheory.Mem.Col2.starE Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Pdv
theorem _root_.solution : ∀ {B : Base} {X : PreX B.toPre} (I : TC B X), I.Ok → TC.Pins B X → ∀ (l : I.Laws) (Z : TC.Later B (I.cols l)), ∀ (l0 : I.Law0 l), ∀ (L : SizeData₂ (I.rec7 l Z)) (hT : GatTies (I.rec7 l Z)) (Gi : G.Inst (I.rec7 l Z) L) (Gl : G.LatInst (I.rec7 l Z)) (K : G.Consts) (Y : DivX (I.rec7 l Z)) (cX : ExtraC) (ex : Extra (I.rec7 l Z) L hT Gi Gl K Y cX) (t : KerEntTied ex), GlobalTheory.Pdv.ColNorm I → ColIn.JetsIn I → ex.tw = I.tw l l0 Z → I.StdKer l Z t → GlobalTheory.Pdv.IsEntC t → GlobalTheory.Pdv.Duty t := by
  intro B X I hOk hP l Z l0 L hT Gi Gl K Y cX ex t hN hJ htw hS hE
  obtain ⟨t', hS', hR', -⟩ := GlobalTheory.T.standardKernelData_with_standardBaseLevels I hOk hP l Z L hT Gi Gl K Y cX ex t hS
  refine ⟨GlobalTheory.T.columnSide_properties_trueColumns I hOk hP l Z L hT Gi Gl K Y cX ex t hN hS, hE, GlobalTheory.T.coefficientFieldCondition_of_standardKernelComparison I hOk hP l Z L hT Gi Gl K Y cX ex t hJ hS,
    ⟨t', GlobalTheory.T.columnSide_properties_trueColumns I hOk hP l Z L hT Gi Gl K Y cX ex t' hN hS', ?_⟩⟩
  intro u μ _
  refine ⟨GlobalTheory.Pdv.stabStd I l Z u μ, ?_, GlobalTheory.T.trueChain_stabilizers_eq_standardBaseLevel_points I hOk hP l Z L hT Gi Gl K Y cX ex t' hN hS' hR' u μ⟩
  rw [htw]
  exact GlobalTheory.T.trueChain_complexForms_stabiliser_law I hOk hP l Z l0 Y.Qp t'.O hS'.O u μ
end GlobalTheory.Pdv
