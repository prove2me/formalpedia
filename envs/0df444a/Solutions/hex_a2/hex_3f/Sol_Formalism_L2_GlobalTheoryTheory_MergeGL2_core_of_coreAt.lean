-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2.core_of_coreAt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T12:09:18.090465+00:00
-- url     : https://prove2.me/submissions/8e0ac4e8-75a6-4ab6-b01c-67e8ad63bc46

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
namespace Formalism.L2.GlobalTheoryTheory.MergeGL2
theorem _root_.solution (q d : ℕ) [Fact q.Prime] [Fact d.Prime] (A Cord eD eL K cHH eK CL eW KW ε x : ℝ)
    (hP : LBr2.PrimePairBounds ε CL x q d) (h : CoreAt q d A Cord eD eL K cHH eK eW KW ε x) :
    LChain6.Chain6Core A Cord eD eL K cHH eK CL eW KW ε x := by
  obtain ⟨e, Ω, i1, W, i2, i3, m, k, C, N, TT, T2, a, btH, w, Fc, Rw, O, Lp, P, π, s, sB, BAD, Sig, η, κ, off, g₁, g₂, logOm,
    C0, cZ, cL, cE5, c5, C0S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩ := h
  exact ⟨e, q, d, inferInstance, inferInstance, Ω, i1, W, i2, i3, m, k, C, N, TT, T2, a, btH, w, Fc, Rw, O, Lp, P, π, s, sB, BAD,
    Sig, η, κ, off, g₁, g₂, logOm, C0, cZ, cL, cE5, c5, C0S, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, hP, h11, h12, h13, h14, h15⟩
end Formalism.L2.GlobalTheoryTheory.MergeGL2
