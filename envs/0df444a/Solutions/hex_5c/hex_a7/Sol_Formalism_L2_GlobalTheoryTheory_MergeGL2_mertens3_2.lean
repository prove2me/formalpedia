-- Prove2me | solution 2 for Formalism.L2.GlobalTheoryTheory.MergeGL2.mertens3
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T12:43:42.478891+00:00
-- url     : https://prove2.me/submissions/4ae4532c-e389-408d-bbc5-b76c015a566e

import Definitions.hex_52.hex_df.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_PrimeCongruenceConditions
import Definitions.hex_4f.hex_33.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_AnalyticFirstToLatticeDiscriminant
import Definitions.hex_44.hex_be.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmoothedRemainderRealIntegralFormula
import Mathlib
import Definitions.hex_bb.hex_91.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ExpNegLeDivPowFour
import Definitions.hex_0a.hex_c9.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimesInProgressionCountLowerBound
import Definitions.hex_a4.hex_5c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SmallPrimeFactorSumBound
import Definitions.hex_7d.hex_bf.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PsiZeroIntegral
import Definitions.hex_d5.hex_dc.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_HasDerivAtLogSquareAntiderivative
import Definitions.hex_08.hex_b4.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_ShortIntervalImpliesProgressionsStatement
import Definitions.hex_5b.hex_50.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_SizeEstimates
import Definitions.hex_8a.hex_99.Def_Formalism_GL3MeanSquares_ZeroFreeRegionGl2PrimeChoiceResults
import Definitions.hex_b1.hex_4f.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_CongruenceSubgroupTorsionFree
import Definitions.hex_a2.hex_ad.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_NoExceptionalOfNoRealZero
import Definitions.hex_f1.hex_08.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_PrimePairOfBoxAndWeakMeanSquareHypotheses
import Definitions.hex_26.hex_fa.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountOfZeroDensity
import Definitions.hex_ad.hex_83.Def_Formalism_LocalToGlobal_GlobalTheory_GL2_Statement
import Definitions.hex_3e.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
import Theorems.hex_ee.hex_70.Thm_Formalism_HermitianLattices_Ext_BoxTail_tail_mertens_nat
import Theorems.hex_de.hex_b5.Thm_Formalism_HermitianLattices_Ext_BoxTail_tail_mertens_psi
import Theorems.hex_9a.hex_f5.Thm_Formalism_LFunctionChainParameters_SectionsFourToSixTransfer_Model_h6


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.MergeGL2
open Formalism.LFunctionChainParameters Formalism.HermitianLattices
open ArithmeticFunction Finset
namespace Formalism.L2.GlobalTheoryTheory.MergeGL2
theorem _root_.solution (y : ℝ) (hy : 2 ≤ y) :
    ∑ n ∈ Icc 1 ⌊y⌋₊, (Λ n : ℝ) / (n : ℝ) ≤ 3 * (Real.log 4 + 4) * Real.log y := by
  have hC : (0 : ℝ) ≤ Real.log 4 + 4 := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 4 by norm_num)
    linarith
  have hfl : 2 ≤ ⌊y⌋₊ := Nat.le_floor (by exact_mod_cast hy)
  obtain ⟨N, hN⟩ : ∃ N, ⌊y⌋₊ = N + 1 := ⟨⌊y⌋₊ - 1, by omega⟩
  have hNy : (N : ℝ) + 1 ≤ y := by
    have := Nat.floor_le (show (0 : ℝ) ≤ y by linarith)
    rw [hN] at this
    exact_mod_cast this
  have hN0 : (0 : ℝ) < (N : ℝ) + 1 := by positivity
  rw [hN]
  have h1 := Ext.BoxTail.tail_mertens_nat N
  have h2 := Ext.BoxTail.tail_mertens_psi (N + 1)
  push_cast at h2
  have h3 : (∑ n ∈ Icc 1 (N + 1), (Λ n : ℝ)) / ((N : ℝ) + 1) ≤ Real.log 4 + 4 := by
    rw [div_le_iff₀ hN0]
    exact h2
  have h4 : Real.log ((N : ℝ) + 1) ≤ Real.log y := Real.log_le_log hN0 hNy
  have h5 : (1 : ℝ) / 2 ≤ Real.log y := by
    have := Real.log_two_gt_d9
    have h6 : Real.log 2 ≤ Real.log y := Real.log_le_log (by norm_num) hy
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h4 hC, mul_le_mul_of_nonneg_left h5 hC]
end Formalism.L2.GlobalTheoryTheory.MergeGL2
