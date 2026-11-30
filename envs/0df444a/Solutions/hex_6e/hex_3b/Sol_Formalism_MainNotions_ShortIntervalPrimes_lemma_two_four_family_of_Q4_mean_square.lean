-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.lemma_two_four_family_of_Q4_mean_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:16:30.620364+00:00
-- url     : https://prove2.me/submissions/4985c22e-cc7d-4c16-8f8a-fc47492d91e7

import Definitions.hex_b0.hex_98.Def_Formalism_SharpRestriction_GlobalSchurBounds_ShortIntervalPrimes
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_ae.hex_d4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealHasDerivBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_6a.hex_61.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CharacterEstimateOfHypothesis
import Definitions.hex_83.hex_fc.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_LipschitzWeightAndMinimum
import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_cc.hex_9d.Def_Formalism_ZetaNonvanishing_GzLipschitz
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_d0.hex_5f.Def_Formalism_SharpRestriction_GlobalSchurBounds_FirstClaimLemmaTwoFourOfLemmaTwoThree
import Theorems.hex_0b.hex_22.Thm_Formalism_MainNotions_ShortIntervalPrimes_lemma_two_four_iff_both_claims
import Theorems.hex_e9.hex_51.Thm_Formalism_MainNotions_ShortIntervalPrimes_first_claim_lemma_two_four_family

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ShortIntervalPrimes
open Finset Filter Topology ArithmeticFunction MeasureTheory Formalism.MainNotions.GlobalTheoryTheory
open Br
local notation "OQ" => NumberField.RingOfIntegers ℚ
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {eps : ℝ} (he0 : 0 < eps) (he1 : eps < 1) (Fm : Formalism.MainNotions.FamP eps) (h8 : FamilyTemperatureAsymptotic Fm)
    (hb : ∃ C : ℝ, 0 < C ∧ ∃ x0 : ℝ, 1 < x0 ∧ ∀ x ≥ x0, ∀ _i : Fm.Ix x, Conclusion4b x eps C) : SlopeLemmaFamily Fm := by
  obtain ⟨xa, hxa, ha⟩ := first_claim_lemma_two_four_family he0 he1 Fm h8
  obtain ⟨C, hC, xb, hxb, hb⟩ := hb
  exact ⟨C, hC, max xa xb, lt_of_lt_of_le hxa (le_max_left _ _), fun x hx i =>
    (lemma_two_four_iff_both_claims _ x eps C).2 ⟨ha x ((le_max_left _ _).trans hx) i, hb x ((le_max_right _ _).trans hx) i⟩⟩
end Formalism.MainNotions.ShortIntervalPrimes
