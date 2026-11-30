-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.primes_in_progressions_short_intervals
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T21:58:46.320736+00:00
-- url     : https://prove2.me/submissions/38b6cb3b-d934-48c2-a3d1-911e1d0fc402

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
import Theorems.hex_0e.hex_e7.Thm_Formalism_MainNotions_ShortIntervalPrimes_rhoErr_eq
import Theorems.hex_c3.hex_86.Thm_Formalism_MainNotions_ShortIntervalPrimes_Bmod_idQ
import Theorems.hex_07.hex_47.Thm_Formalism_MainNotions_ShortIntervalPrimes_idQ_ne_bot
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_55.hex_01.Thm_Formalism_landauIteratedDerivatives_key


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
theorem _root_.solution {cQ C0 Cr cr c1 c2 : ℝ} (h : ShortIntervalLowerBound ℚ cQ C0 Cr cr c1 c2) (hd : RatDict) :
    Formalism.HermitianLattices.GL2PrimeSums.PrimesAPInterval C0 Cr cr c2 := by
  intro m a hm hcop Y hh hY hh1 hρ hB7
  obtain ⟨hco, hcount⟩ := hd m a hm hcop
  have hne : idQ m ≠ ⊥ := idQ_ne_bot (by omega)
  have key := (h (idQ m) hne Y (by rw [Bmod_idQ]; exact hY)).2 (idQ a) hco hh
    (by rw [Bmod_idQ, rhoErr_eq]; exact hρ) hh1 (by rw [Bmod_idQ]; exact hB7)
  rw [Bmod_idQ] at key
  exact key.trans (by exact_mod_cast hcount Y hh)
end Formalism.MainNotions.ShortIntervalPrimes
