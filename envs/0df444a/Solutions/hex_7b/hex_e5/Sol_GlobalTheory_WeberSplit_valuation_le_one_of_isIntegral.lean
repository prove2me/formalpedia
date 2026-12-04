-- Prove2me | solution 1 for GlobalTheory.WeberSplit.valuation_le_one_of_isIntegral
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T22:28:28.93768+00:00
-- url     : https://prove2.me/submissions/2ef097fc-5fcb-44f8-be2c-efa7ef5d18ae

import Mathlib
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Definitions_HeightFunctions_FiniteDimensionalOfSz
import Definitions.hex_65.hex_75.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_LFunctionPositiveConductorFourEight
import Definitions.hex_1e.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberInvariantCongruencesImaginaryQuadratic
import Definitions.hex_48.hex_55.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_WeberValuesFiniteAlgebraicPermutedStatement
import Definitions.hex_5d.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_NcardPrimesEqFinrankOfFrobeniusFixesStatement
import Definitions.hex_ad.hex_86.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LatticeDeterminedByInvariants
import Definitions.hex_62.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_ModularJExpansionAndPolynomialAndIsIntegral
import Definitions.hex_a4.hex_61.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_AddMonoidHomEqZeroOfEventually
import Definitions.hex_e2.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsRingEquivComplexCompEq
import Definitions.hex_78.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_PrimesOneModNSplitCompletelyWeberField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial GlobalTheory.FieldSize
open scoped IntermediateField
open GlobalTheory GlobalTheory.WeberSplit
namespace GlobalTheory.WeberSplit
theorem _root_.solution (W : ValuationSubring ℂ) {x : ℂ} (hx : IsIntegral ℤ x) :
    W.valuation x ≤ 1 := by
  have h1 : IsIntegral W.toLocalSubring.toSubring x := hx.tower_top
  exact (W.valuation_le_one_iff x).mpr
    (LocalSubring.mem_of_isMax_of_isIntegral W.isMax_toLocalSubring h1)
end GlobalTheory.WeberSplit
