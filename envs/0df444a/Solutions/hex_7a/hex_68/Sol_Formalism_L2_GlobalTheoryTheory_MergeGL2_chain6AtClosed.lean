-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2.chain6AtClosed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-02T12:58:19.10949+00:00
-- url     : https://prove2.me/submissions/a529b75c-bd12-4f75-a351-c083b5dae18f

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
import Theorems.hex_f2.hex_bc.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_chain6At
import Theorems.hex_b0.hex_5e.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_analyticEndClosed
import Theorems.hex_a2.hex_3f.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_core_of_coreAt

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
theorem _root_.solution : Chain6AtClosed := by
  obtain ⟨Cord, hC, h⟩ := chain6At
  obtain ⟨c', _, hE⟩ := analyticEndClosed
  refine ⟨Cord, hC, fun eD eL A K cHH eK eW KW ε C₄ x₄ hε hε4 hA hC₄ hZ hM => ?_⟩
  obtain ⟨xa, hxa⟩ := h eD eL A K cHH eK CVal0 eW KW ε hε hε4 hA
  obtain ⟨xb, hxb⟩ := hE ε A C₄ x₄ hε (by linarith) hA hC₄ hZ hM
  refine ⟨max xa xb, fun x hx => ?_⟩
  obtain ⟨_, iq, id, hEnd⟩ := hxb x (le_trans (le_max_right _ _) hx)
  exact ⟨iq, id, fun hc => hxa x (le_trans (le_max_left _ _) hx)
    (core_of_coreAt _ _ A Cord eD eL K cHH eK CVal0 eW KW ε x hEnd.1 hc)⟩
end Formalism.L2.GlobalTheoryTheory.MergeGL2
