-- Prove2me | solution 1 for GlobalTheory.ThetaJets.jetsPh_all
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:03:16.254243+00:00
-- url     : https://prove2.me/submissions/bd30b325-f604-40f8-8df0-a6a63cfe9098

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_28.hex_d8.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_LevelRestrictionOfGroupLawHolds
import Definitions.hex_c3.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaCubeRelationIntegralFormalGroupBiadditiveStatement
import Definitions.hex_66.hex_72.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLawsStatement
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmNormalizedThetaJetsIntegral
import Theorems.hex_6b.hex_3b.Thm_Formalism_MainNotions_Ext_CutA_jetsHigh_holds
import Theorems.hex_16.hex_d8.Thm_Formalism_MainNotions_Ext_CutA_jetsOne_holds
import Theorems.hex_98.hex_a9.Thm_Formalism_MainNotions_Ext_CutA_jetsTwo_holds
import Theorems.hex_d0.hex_b4.Thm_GlobalTheory_T_cmThetaPoints_integral_norm_conjugate_laws
import Theorems.hex_22.hex_95.Thm_GlobalTheory_T_theta_cube_relation_integral_formalGroup_biadditive
import Theorems.hex_d4.hex_61.Thm_P2M_Formalism_MainNotions_Ext_CutA_jetsPh_of__7d199ec41c8a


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
open GlobalTheory GlobalTheory.ThetaJets
namespace GlobalTheory.ThetaJets
theorem _root_.solution : ∀ D : D7, GL3Theta.jetsPh D := fun D =>
  Formalism.MainNotions.Ext.CutA.jetsPh_of' Formalism.MainNotions.Ext.CutA.jetsHigh_holds Formalism.MainNotions.Ext.CutA.jetsOne_holds
    Formalism.MainNotions.Ext.CutA.jetsTwo_holds D (GlobalTheory.T.theta_cube_relation_integral_formalGroup_biadditive D).1 (GlobalTheory.T.cmThetaPoints_integral_norm_conjugate_laws D).2.1 (GlobalTheory.T.cmThetaPoints_integral_norm_conjugate_laws D).2.2
end GlobalTheory.ThetaJets
