-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.lemma_two_three_of_siegel_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:20:34.695108+00:00
-- url     : https://prove2.me/submissions/fc6779e5-6690-429c-ab5e-e8fe76b81e0d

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
import Theorems.hex_02.hex_88.Thm_Formalism_MainNotions_ShortIntervalPrimes_lemma_two_three_of_Q4_both_fields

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
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h8 : FamilyTemperatureAsymptotic Fm) (hGQ : GrBound ℚ) (hDQ : Deg2Bound ℚ)
    (hK : ∀ x > 1, ∀ i : Fm.Ix x, GrBound (Fm.D x i).host.K ∧ Deg2Bound (Fm.D x i).host.K) : Conclusion3Family Fm := by
  obtain ⟨C0, Cr, cr, cQ, c1', hC0, hCr, hcr, hcQ, -, h⟩ := h8
  intro cQ' hcQ'
  obtain ⟨C0', c1, c2, p1, p2, p3, hh⟩ := lemma_two_three_of_Q4_both_fields C0 Cr cr cQ cQ' hC0 hCr hcr hcQ hcQ'
  exact ⟨C0', Cr, cr, c1, c2, p1, hCr, hcr, p2, p3,
    fun x hx i => hh _ c1' (h x hx i) hGQ hDQ (hK x hx i).1 (hK x hx i).2⟩
end Formalism.MainNotions.ShortIntervalPrimes
