-- Prove2me | solution 1 for GlobalTheory.CMEndo.endo_all
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:19:12.957052+00:00
-- url     : https://prove2.me/submissions/2d759f85-7670-4563-9bdf-6773250171ae

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_0a.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DifferentiableSqTh
import Definitions.hex_4a.hex_4b.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_AdditionIdentityOfSigmaFormulaUnit
import Definitions.hex_49.hex_f3.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_RetcutA
import Definitions.hex_e8.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_BeConjOfNormHolds
import Definitions.hex_12.hex_bf.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_UnitTraceSumBounds_FormalGroupLawFirstHalfHolds
import Definitions.hex_56.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaCubeRelationIntegralFormalGroupBiadditive
import Definitions.hex_d0.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulByIntegralIsClosed
import Definitions.hex_c0.hex_59.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_CoeffSubstInvMemOfTwoLeOrder
import Definitions.hex_f4.hex_dc.Def_ReciprocityTheory_ReductiveGroups_UnramifiedIntegrals_FgBasic
import Definitions.hex_25.hex_20.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FstMemClosureNatCast
import Definitions.hex_03.hex_f6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormPrime
import Definitions.hex_a2.hex_de.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PhAtMulByNorm
import Definitions.hex_34.hex_27.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CmThetaPointsIntegralNormConjugateLaws
import Theorems.hex_01.hex_16.Thm_Formalism_MainNotions_Ext_CutA_beConjOfNorm_holds
import Theorems.hex_95.hex_f1.Thm_Formalism_MainNotions_Ext_CutA_phNormClosed_holds
import Theorems.hex_4c.hex_42.Thm_Formalism_MainNotions_Ext_CutA_phNormOfUnits_holds
import Theorems.hex_a9.hex_c0.Thm_GlobalTheory_CMEndo_endInt_all
import Theorems.hex_f3.hex_36.Thm_GlobalTheory_CMNormPhi_phAt_mulBy_norm
import Theorems.hex_9c.hex_4d.Thm_GlobalTheory_ThetaCube_cube_addInt_beBiadd
import Theorems.hex_b3.hex_96.Thm_P2M_Formalism_MainNotions_Ext_CutA_beConj_of__b2ab881f11ba
import Theorems.hex_5e.hex_64.Thm_P2M_Formalism_MainNotions_Ext_CutA_phNorm_of__620e6ee6a766
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false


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
noncomputable section
open GlobalTheory GlobalTheory.CMEndo
theorem solution : ∀ D : D7, GL3Theta.endInt D ∧ GL3Theta.phNorm D ∧ GL3Theta.beConj D := by
  intro D
  have he := endInt_all D
  have ha := (GlobalTheory.ThetaCube.cube_addInt_beBiadd D).2.1
  have hB := (GlobalTheory.ThetaCube.cube_addInt_beBiadd D).2.2
  have hok : Formalism.MainNotions.Ext.CutA.PhNormOK D := GlobalTheory.CMNormPhi.phAt_mulBy_norm D he ha
  have hn := Formalism.MainNotions.Ext.CutA.phNorm_of' Formalism.MainNotions.Ext.CutA.phNormOfUnits_holds Formalism.MainNotions.Ext.CutA.phNormClosed_holds D hok he ha hB
  exact ⟨he, hn, Formalism.MainNotions.Ext.CutA.beConj_of' Formalism.MainNotions.Ext.CutA.beConjOfNorm_holds D he ha hn hB⟩
