-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.stmtF_of_rest
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:33:56.76274+00:00
-- url     : https://prove2.me/submissions/1016299f-636e-4586-8069-fdf64f44b13a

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
import Theorems.hex_ff.hex_fb.Thm_Formalism_MainNotions_ShortIntervalPrimes_proposition_eleven_one_family
import Theorems.hex_f9.hex_b7.Thm_Formalism_MainNotions_ShortIntervalPrimes_lemma_two_two_family_of_admitted
import Theorems.hex_fa.hex_7f.Thm_Formalism_MainNotions_ShortIntervalPrimes_proposition_six_norm_family_of_admitted
import Theorems.hex_2f.hex_fa.Thm_Formalism_MainNotions_ShortIntervalPrimes_proposition_six_family_of_admitted
import Theorems.hex_a9.hex_20.Thm_Formalism_MainNotions_ShortIntervalPrimes_proposition_seven_remainder_family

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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
    (h : AdmF Fm → Conclusion3Family Fm ∧ SlopeLemmaFamily Fm ∧ SlopeLossFamily Fm ∧
      (∀ C c : ℝ, 0 < C → 0 < c → ∃ x0 : ℝ, 1 < x0 ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x, division_rows_rational_lattice (Fm.D x i) x eps C c) ∧
      FamilyAuxiliaryPrimesBound Fm) : KudlaFamilyStatement Fm := by
  intro hA
  obtain ⟨h3, h4, h5, h7, h8⟩ := h hA
  obtain ⟨-, -, -, -, -, a6, a7, -, a9, a10, a11⟩ := hA
  exact ⟨proposition_eleven_one_family Fm, lemma_two_two_family_of_admitted Fm a6 a7 a11, h3, h4, h5, proposition_six_family_of_admitted Fm a6 a7 a11,
    ⟨h7, proposition_seven_remainder_family Fm a9 a10⟩, h8, proposition_six_norm_family_of_admitted Fm a6 a7 a11⟩
end Formalism.MainNotions.ShortIntervalPrimes
