-- Prove2me | solution 1 for GlobalTheory.InputsAtRecord.exists_gen_eta
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T19:50:26.656194+00:00
-- url     : https://prove2.me/submissions/0b63f708-3acd-4ec6-81e2-d958bfaa881c

import Mathlib
import Definitions.hex_56.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_ConclOfInputs4
import Definitions.hex_37.hex_60.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_NoCommonZeroSt
import Definitions.hex_b0.hex_4c.Def_Formalism_LocalToGlobal_ProjectiveLattices_DepthTie
import Definitions.hex_c7.hex_00.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_HodgeTateInclusionChartCharactersStatement
import Definitions.hex_b9.hex_74.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_CombinedBoundForRunScalarsStatement
import Definitions.hex_ae.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_TorusSplitting_ExistsScalarWeightAuxiliaryFormOfRunConditionsStatement
import Definitions.hex_26.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsAdmissibleThetaLatticeGeneratorsStatement
import Definitions.hex_00.hex_be.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RunHypothesesFormsScalarsOfParameterConditionsStatement
import Definitions.hex_c6.hex_93.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_IntegralFormsLogSupNormLowerBoundAbsoluteStatement
import Definitions.hex_10.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ThetaNetDimensionAndPointCountBound
import Definitions.hex_38.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PageBoundPolynomialDomination
import Definitions.hex_dc.hex_78.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsPrimeDataCurveLiftingHeightBoundsStatement
import Definitions.hex_f3.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RecursivePageLatticeBoundStatement
import Definitions.hex_38.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesIndefiniteLiftIndexStatement
import Definitions.hex_a9.hex_00.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_CuspFormBasisSharesDefiniteLiftIndexStatement
import Definitions.hex_27.hex_af.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsIndexBoundHypothesesWithNetAllValuedPoints
import Theorems.hex_19.hex_a1.Thm_GlobalTheory_InputsAtRecord_genOK_refill
import Theorems.hex_c0.hex_08.Thm_GlobalTheory_NoCommonZeroCompare_IsQuad_cc
import Theorems.hex_eb.hex_a2.Thm_GlobalTheory_T_exists_admissible_thetaLatticeGenerators
import Theorems.hex_4c.hex_39.Thm_GlobalTheory_T_exists_scalarWeight_auxiliaryForm_of_runConditions
import Theorems.hex_73.hex_b2.Thm_P2M_GlobalTheory_SW_RecSum_what__64d88fdf33d4
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.WeightAlgebra Formalism.MainNotions.DIV.Cons Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.RunJoin GlobalTheory.RunIn GlobalTheory.FinalJoin
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 400000
open GlobalTheory GlobalTheory.InputsAtRecord
namespace GlobalTheory.InputsAtRecord
theorem _root_.solution (D : D7) (T : Top D) (h : LawsP T) (hinj : Function.Injective D.what₂.OtoLL) (EX : ErrX D) (p j : ℕ)
    (hj : InR D j) (large₂ : SizeData₂ D) (H : KHyp) (C2 A2 CT : ℝ) (ka wL wF : WeightFamilies.Wt D j) (Tn nP nW : ℕ) (h0 : ℝ)
    (hO : GlobalTheory.PtTie.Oriented T EX) (hP : PageOK large₂ (recPJ h j hj) H C2 A2 CT ka wL wF Tn nP nW h0) :
    ∃ G : GlobalFamilyData (recPJ h j hj) ka wL wF,
      GenOK h j hj large₂ G (scalOfP (recB h.toLawsCore) hinj EX p ka wL wF Tn) (cc D large₂ C2 A2 7 wL) ∧
      (j < D.R.m → EtaOK h j hj large₂ wL G.iet G.et) := by
  obtain ⟨G, hG⟩ := GlobalTheory.T.exists_admissible_thetaLatticeGenerators D T h hinj EX p j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hO hP
  by_cases hlt : j < D.R.m
  · obtain ⟨i, et, hE⟩ := GlobalTheory.T.exists_scalarWeight_auxiliaryForm_of_runConditions D T h j hj large₂ H C2 A2 CT ka wL wF Tn nP nW h0 hP hlt
    exact ⟨FamilyHypotheses.refill G G.del G.th' G.rz G.alz G.th0 G.zc G.rq G.th i et,
      genOK_refill h j hj large₂ G _ _ hG _ _ _ _ _ _ _ _ _ _, fun _ => hE⟩
  · exact ⟨G, hG, fun h' => absurd h' hlt⟩
end GlobalTheory.InputsAtRecord
