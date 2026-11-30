-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.proposition_eleven_two_of_characters
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:00:55.541235+00:00
-- url     : https://prove2.me/submissions/1198ee96-5d82-4822-9acf-b20d494d6541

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
import Theorems.hex_5e.hex_51.Thm_Formalism_MainNotions_ShortIntervalPrimes_lemma_two_two_of_count_and_psi_bounds
import Theorems.hex_51.hex_62.Thm_Formalism_MainNotions_ShortIntervalPrimes_psiBounds_of_adm
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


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
theorem _root_.solution {eps : ℝ} (h0 : 0 < eps) (h1 : eps < 1) {Cq c C7 C11 : ℝ} (hCq : 0 < Cq) (hc : 0 < c) (hC7 : 0 < C7)
    (hC11 : 0 < C11) (D0 : D7) (h6 : adm6 D0 Cq c) (h7 : adm7 D0 C7) (h11 : adm11 D0 C11) :
    ∃ C x0 : ℝ, 0 < C ∧ 1 < x0 ∧ ∀ x ≥ x0, ∀ D : D7, Conclusion2 D x eps C := by
  obtain ⟨C1, c1, hC1, hc1, H⟩ := psiBounds_of_adm hc hC7 hC11 D0 h6 h7 h11
  obtain ⟨C, x0, hC, hx0, h⟩ := lemma_two_two_of_count_and_psi_bounds h0 h1 hC1 hc1 H hCq.le
  exact ⟨C, x0, hC, hx0, fun x hx D => h x hx D c h6⟩
end Formalism.MainNotions.ShortIntervalPrimes
