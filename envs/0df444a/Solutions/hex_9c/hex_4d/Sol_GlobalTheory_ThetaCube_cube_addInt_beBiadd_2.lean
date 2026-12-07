-- Prove2me | solution 2 for GlobalTheory.ThetaCube.cube_addInt_beBiadd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:16:30.717827+00:00
-- url     : https://prove2.me/submissions/78239410-36b2-4469-aa1f-02f06c3d9ff7

import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_f3.hex_ce.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_TheoremOfCubeOfAdditionFormulas
import Definitions.hex_d0.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SigmaStarAdditionFormulaPadicModelParameterStatement
import Definitions.hex_31.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrobeniusStickelbergerPadicDeterminantFormulaStatement
import Definitions.hex_56.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaCubeRelationIntegralFormalGroupBiadditive
import Theorems.hex_43.hex_eb.Thm_Formalism_MainNotions_Ext_CutA_theorem_of_cube_of_addition_formulas
import Theorems.hex_f0.hex_0b.Thm_Formalism_MainNotions_Ext_addInt_holds
import Theorems.hex_b2.hex_cc.Thm_Formalism_MainNotions_Ext_beBiadd_of_cube
import Theorems.hex_b4.hex_19.Thm_GlobalTheory_T_pAdicFrobeniusStickelberger_of_d7_datum
import Theorems.hex_5e.hex_da.Thm_GlobalTheory_T_sigmaStar_addition_formula_padic_modelParameter


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum
open scoped BigOperators
open GlobalTheory GlobalTheory.ThetaCube
namespace GlobalTheory.ThetaCube
theorem _root_.solution : ∀ D : D7, GL3Theta.cube D ∧ GL3Theta.addInt D ∧ GL3Theta.beBiadd D := by
  intro D
  have hc : GL3Theta.cube D := Formalism.MainNotions.Ext.CutA.theorem_of_cube_of_addition_formulas D (GlobalTheory.T.sigmaStar_addition_formula_padic_modelParameter D) (GlobalTheory.T.pAdicFrobeniusStickelberger_of_d7_datum D)
  exact ⟨hc, Formalism.MainNotions.Ext.addInt_holds D, Formalism.MainNotions.Ext.beBiadd_of_cube D hc⟩
end GlobalTheory.ThetaCube
