-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2.analytic_conclusion_of_prop_2_5
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T18:34:33.94199+00:00
-- url     : https://prove2.me/submissions/3b53a5e1-5a34-4859-8f11-d8fbdb571ff4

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
namespace Formalism.L2.GlobalTheoryTheory.MergeGL2
theorem _root_.solution {c' : ℝ} (h : LChain6.HostAn c') (ε A : ℝ) (hε : 0 < ε) (hA : 0 < A) :
    ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ (C : ℝ) (q d : ℕ) [Fact q.Prime] [Fact d.Prime],
      LBr2.PrimePairBounds ε C x q d → EndFor c' ε A C x q d := by
  obtain ⟨x₀, hx₀⟩ := h ε A hε hA
  exact ⟨x₀, fun x hx C q d _ _ hP => ⟨hP, (hx₀ x hx C q d hP).1, (hx₀ x hx C q d hP).2⟩⟩
end Formalism.L2.GlobalTheoryTheory.MergeGL2
