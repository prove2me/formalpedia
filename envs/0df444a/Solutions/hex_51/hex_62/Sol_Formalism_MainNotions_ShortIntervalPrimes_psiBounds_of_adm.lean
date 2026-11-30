-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.psiBounds_of_adm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:47:03.052394+00:00
-- url     : https://prove2.me/submissions/369df635-67f7-4bd5-bcf5-ac420b6b83fb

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
import Theorems.hex_ff.hex_1c.Thm_Formalism_MainNotions_ShortIntervalPrimes_psiBounds_of
import Theorems.hex_ec.hex_a9.Thm_Formalism_MainNotions_ShortIntervalPrimes_first_psi_bound_of_zero_sum
import Theorems.hex_cd.hex_34.Thm_Formalism_MainNotions_ShortIntervalPrimes_zeroSum_of
import Theorems.hex_39.hex_39.Thm_Formalism_MainNotions_ShortIntervalPrimes_second_psi_bound_of_region_and_zero_sum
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
theorem _root_.solution {Cq c C7 C11 : ℝ} (hc : 0 < c) (hC7 : 0 < C7) (hC11 : 0 < C11) (D : D7)
    (h6 : adm6 D Cq c) (h7 : adm7 D C7) (h11 : adm11 D C11) :
    ∃ C1 c1 : ℝ, 0 < C1 ∧ 0 < c1 ∧ PsiBounds C1 c1 := by
  have hZ : ZeroSum (28800 * C11) := zeroSum_of hC11 D h7 h11
  have hC2 : 0 < 28800 * C11 := by positivity
  obtain ⟨B, c1, hB, hc1, hH2⟩ := second_psi_bound_of_region_and_zero_sum hc hC7 hC2 D h6 h7 hZ
  exact ⟨max (C7 * (5 + 28800 * C11) + 28800 * C11) B, c1, lt_of_lt_of_le hB (le_max_right _ _), hc1,
    psiBounds_of (first_psi_bound_of_zero_sum hC7 hC2.le D h7 hZ) hH2⟩
end Formalism.MainNotions.ShortIntervalPrimes
