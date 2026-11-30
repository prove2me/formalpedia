-- Prove2me | solution 1 for Formalism.MainNotions.ShortIntervalPrimes.proposition_seven_remainder_family
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T22:08:26.633474+00:00
-- url     : https://prove2.me/submissions/61173491-5b06-4786-b525-d4e307028112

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
import Theorems.hex_a6.hex_0a.Thm_Formalism_MainNotions_ShortIntervalPrimes_fam_eps
import Theorems.hex_ee.hex_d8.Thm_Formalism_MainNotions_ShortIntervalPrimes_proposition_seven_remainder_quarter
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_4c.hex_1c.Thm_Formalism_MainNotions_ShortIntervalPrimes_fam_sizes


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
theorem _root_.solution {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps) (h9 : proportionalityInputFamily Fm) (h10 : compactDualInputFamily Fm) :
    ∃ c : ℝ, 0 < c ∧ ∃ x0 : ℝ, 1 < x0 ∧ ∀ x ≥ x0, ∀ i : Fm.Ix x, TstarLogLowerBound (Fm.D x i) x eps c := by
  have heps : 0 ≤ eps := (fam_eps Fm).1.le
  obtain ⟨x9, -, h9⟩ := h9
  obtain ⟨x10, -, h10⟩ := h10 1 one_pos
  refine ⟨1 / 4, by norm_num, max (max x9 x10) (max 64 (Fm.x1 + 1)),
    lt_of_lt_of_le (by norm_num) ((le_max_left _ _).trans (le_max_right _ _)), ?_⟩
  intro x hx i
  have a9 : x9 ≤ x := ((le_max_left _ _).trans (le_max_left _ _)).trans hx
  have a10 : x10 ≤ x := ((le_max_right _ _).trans (le_max_left _ _)).trans hx
  have a64 : 64 ≤ x := ((le_max_left _ _).trans (le_max_right _ _)).trans hx
  have a1 : Fm.x1 < x := lt_of_lt_of_le (by linarith) (((le_max_right _ _).trans (le_max_right _ _)).trans hx)
  refine proposition_seven_remainder_quarter _ x eps (h9 x a9 i) (h10 x a10 i) ?_
  have hm := (fam_sizes Fm x a1 i).2.1.1
  have hx0 : 0 < x := by linarith
  have hs8 : 8 ≤ Real.sqrt x := by
    apply Real.le_sqrt_of_sq_le; norm_num; linarith
  have e1 : Real.sqrt (x * x ^ (-(eps / 8))) = Real.sqrt x * x ^ (-(eps / 16)) := by
    rw [Real.sqrt_mul hx0.le, Real.sqrt_eq_rpow (x ^ (-(eps / 8))), ← Real.rpow_mul hx0.le]
    congr 2; ring
  have e2 : x ^ (-(eps / 100)) * (Real.sqrt x * x ^ (-(eps / 16))) * x ^ eps
      = Real.sqrt x * x ^ (-(eps / 100) + -(eps / 16) + eps) := by
    rw [Real.rpow_add hx0, Real.rpow_add hx0]; ring
  have h1 : 1 ≤ x ^ (-(eps / 100) + -(eps / 16) + eps) :=
    Real.one_le_rpow (by linarith) (by linarith)
  have hxe : 0 < x ^ eps := Real.rpow_pos_of_pos hx0 _
  calc (8 : ℝ) ≤ Real.sqrt x * 1 := by linarith
    _ ≤ Real.sqrt x * x ^ (-(eps / 100) + -(eps / 16) + eps) :=
        mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg x)
    _ = x ^ (-(eps / 100)) * Real.sqrt (x * x ^ (-(eps / 8))) * x ^ eps := by rw [e1, e2]
    _ ≤ ((Fm.D x i).R.m : ℝ) * x ^ eps := mul_le_mul_of_nonneg_right hm hxe.le
end Formalism.MainNotions.ShortIntervalPrimes
