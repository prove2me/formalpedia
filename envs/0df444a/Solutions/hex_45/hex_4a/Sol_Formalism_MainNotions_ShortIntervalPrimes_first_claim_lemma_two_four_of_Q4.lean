-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.first_claim_lemma_two_four_of_Q4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:12:27.496447+00:00
-- url     : https://prove2.me/submissions/c898e401-8480-4235-baa3-cc9c3c97d6be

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
import Theorems.hex_ee.hex_66.Thm_Formalism_MainNotions_ShortIntervalPrimes_first_claim_lemma_two_four_of_lemma_two_three
import Theorems.hex_2d.hex_a7.Thm_Formalism_MainNotions_ShortIntervalPrimes_ratDict_holds
import Theorems.hex_0d.hex_ff.Thm_Formalism_MainNotions_ShortIntervalPrimes_lemma_two_three_rat_of_Q4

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
theorem _root_.solution (C0 Cr cr cQ : ℝ) (hC0 : 0 < C0) (hCr : 0 < Cr) (hcr : 0 < cr) (hcQ : 0 < cQ)
    (eps : ℝ) (he0 : 0 < eps) (he1 : eps < 1) :
    ∃ x0 : ℝ, 1 < x0 ∧ ∀ (D : Formalism.BasicNotions.D7) (c1' : ℝ), adm8 D C0 Cr cr cQ c1' → ∀ x : ℝ, x0 ≤ x → Conclusion4a x eps := by
  obtain ⟨C0', c2, p1, p2, h⟩ := lemma_two_three_rat_of_Q4 C0 Cr cr cQ hC0 hCr hcr hcQ
  by_cases hex : ∃ Comparison₂, SiegelZeroExceptionalCharacter ℚ Comparison₂ C0 Cr cr cQ
  · obtain ⟨Comparison₂, hT⟩ := hex
    obtain ⟨x0, hx0, hx⟩ := first_claim_lemma_two_four_of_lemma_two_three p1 hCr hcr p2 (h Comparison₂ hT) ratDict_holds eps he0 he1
    exact ⟨x0, hx0, fun _ _ _ x hxx => hx x hxx⟩
  · exact ⟨2, by norm_num, fun D c1' ha => absurd ⟨_, ha.1⟩ hex⟩
end Formalism.MainNotions.ShortIntervalPrimes
