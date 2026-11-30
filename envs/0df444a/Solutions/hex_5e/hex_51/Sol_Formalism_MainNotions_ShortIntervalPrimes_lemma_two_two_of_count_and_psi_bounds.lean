-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.lemma_two_two_of_count_and_psi_bounds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T22:42:16.026484+00:00
-- url     : https://prove2.me/submissions/c4691c3f-5e0a-4c13-b06b-a5412984bb05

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
import Theorems.hex_85.hex_be.Thm_Formalism_MainNotions_ShortIntervalPrimes_first_claim_lemma_two_two_of_count
import Theorems.hex_bb.hex_56.Thm_Formalism_MainNotions_ShortIntervalPrimes_second_claim_lemma_two_two_of_psi_bounds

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
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory Filter Topology
namespace Formalism.MainNotions.ShortIntervalPrimes
theorem _root_.solution {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) {C1 c1 : ℝ} (hC1 : 0 < C1)
    (hc1 : 0 < c1) (H : PsiBounds C1 c1) {Cq : ℝ} (hCq : 0 ≤ Cq) :
    ∃ C x0 : ℝ, 0 < C ∧ 1 < x0 ∧ ∀ x ≥ x0, ∀ (D : D7) (c : ℝ), adm6 D Cq c → Conclusion2 D x eps C := by
  obtain ⟨C, x0, hC, hx0, h⟩ := second_claim_lemma_two_two_of_psi_bounds h0 h1 hC1 hc1 H
  refine ⟨max C (3 * Cq), x0, lt_of_lt_of_le hC (le_max_left _ _), hx0, ?_⟩
  intro x hx D c h6
  exact ⟨first_claim_lemma_two_two_of_count D Cq c hCq h6 (le_max_right _ _), h x hx _ (le_max_left _ _)⟩
end Formalism.MainNotions.ShortIntervalPrimes
