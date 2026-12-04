-- Prove2me | solution 1 for GlobalTheory.FockTensor.fock_contains_tensor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T11:15:25.408413+00:00
-- url     : https://prove2.me/submissions/b9e62322-a170-4a86-98b7-d5458ab660bc

import Mathlib
import Definitions.hex_55.hex_7e.Def_Formalism_SharpRestriction_Divisibility_SchurIrreducible
import Definitions.hex_c2.hex_29.Def_Formalism_LocalToGlobal_BesselHermitianTheta_DefsReal
import Definitions.hex_14.hex_86.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsFockIPOfFockData
import Definitions.hex_75.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionPowAnalyticVectorNormLeStatement
import Definitions.hex_c4.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockDerivedActionsTensorMembersStatement
import Definitions.hex_6c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProjectorOfIntegrableDiscreteSeriesCoefficientStatement
import Definitions.hex_a4.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnitaryHarishChandraDiscreteSeriesStatement
import Definitions.hex_4b.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockPolynomialsLocallyFiniteRationalWeightsStatement
import Definitions.hex_fb.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockOperatorsLieRepresentationCommuteStatement
import Definitions.hex_c2.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DiscreteSeriesIntegrableCoefficientProjectorStatement
import Definitions.hex_12.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockModelDualPairCasimirApplyStatement
import Definitions.hex_e5.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LowestKTypesJointHarmonicShapeStatement
import Definitions.hex_2e.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_CasimirNumberIdentityDualPairStatement
import Definitions.hex_a9.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_EmbedsOfLowestTypeStatement
import Definitions.hex_96.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SameBlockOfPosC
import Definitions.hex_69.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DerivedActionsAdjointCasimirSymmetricStatement
import Definitions.hex_e2.hex_89.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnitaryQuotientStatement
import Definitions.hex_de.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NormProportionalOfIrreducibleStatement
import Definitions.hex_1c.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_DenseRangeFiniteVectorsDiscreteSeriesStatement
import Definitions.hex_bf.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsIsometryIntertwinerOfDerivedActionStatement
import Definitions.hex_d0.hex_05.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorEmbeddingStatement
import Definitions.hex_b4.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FockSpaceContainsDiscreteSeriesTensor
import Theorems.hex_48.hex_21.Thm_GlobalTheory_FockTensor_arii_of
import Theorems.hex_ee.hex_7f.Thm_GlobalTheory_T_casimir_number_identity_dualPair
import Theorems.hex_77.hex_0d.Thm_GlobalTheory_T_discreteSeries_integrableCoefficient_projector
import Theorems.hex_54.hex_eb.Thm_GlobalTheory_T_lowestKTypes_jointHarmonicShape


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FockTensor
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible MeasureTheory
variable {p q r s : ℕ} {T0 : GrpData (p * r + q * s) (p * s + q * r)} {T1 : GrpData p q}
  {T2 : GrpData r s}
namespace GlobalTheory.FockTensor
theorem _root_.solution : ∀ X : ProvA, admH1 X → admH2 X → DiscreteSeriesBlattner X → DiscreteSeriesPositivity X → admQ5 X →
    CoverHaarIntegration X → admQ7 → admQ8 → ArchimedeanRallisFirst X → ArchimedeanRallisSecond X := by
  intro X _ _ hD1 hD2 h5 h6 h7 h8 h1
  have hD3 := GlobalTheory.T.discreteSeries_integrableCoefficient_projector X hD2 h6
  refine ⟨fun t al be ga de h => ?_, fun t al be ga de h => ?_⟩
  · obtain ⟨hA, -, hG2, hG3⟩ := id h
    obtain ⟨⟨hp1, hp2, -⟩, -⟩ := GlobalTheory.T.lowestKTypes_jointHarmonicShape t al be ga de hA
    have hn : al.length + be.length + (ga.length + de.length) =
      al.length + be.length + ga.length + de.length := by omega
    have hM : al.length + de.length + t + (ga.length + be.length) =
      al.length + be.length + ga.length + de.length + t := by omega
    refine arii_of X hD1 hD3 h5 h7 h8 _ _ (by have := hA.1; omega) hp1 hp2 ?_ ?_ ?_
      (h1.1 t al be ga de h)
    · rw [rangeOfSeventhSum, hn]; exact hG3
    · rw [hM]; exact hG2
    · rw [hn, hM, (GlobalTheory.T.casimir_number_identity_dualPair t al be ga de hA).1]; push_cast; ring
  · obtain ⟨hA, -, hG2, hG3⟩ := id h
    obtain ⟨⟨hp1, -, hp2⟩, -⟩ := GlobalTheory.T.lowestKTypes_jointHarmonicShape t al be ga de hA
    have hn : al.length + be.length + (ga.length + de.length) =
      al.length + be.length + ga.length + de.length := by omega
    have hM : al.length + de.length + (ga.length + be.length + t) =
      al.length + be.length + ga.length + de.length + t := by omega
    refine arii_of X hD1 hD3 h5 h7 h8 _ _ (by have := hA.1; omega) hp1 hp2 ?_ ?_ ?_
      (h1.2 t al be ga de h)
    · rw [rangeOfSeventhSum, hn]; exact hG3
    · rw [hM]; exact hG2
    · rw [hn, hM, (GlobalTheory.T.casimir_number_identity_dualPair t al be ga de hA).2, (GlobalTheory.T.casimir_number_identity_dualPair t al be ga de hA).1]
      push_cast; ring
end GlobalTheory.FockTensor
