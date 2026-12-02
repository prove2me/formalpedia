-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2.analyticEndTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-02T12:56:40.222684+00:00
-- url     : https://prove2.me/submissions/364e6402-cb2a-4bd1-86f2-df3bbea3614a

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
import Theorems.hex_d8.hex_a9.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_analyticEndSel
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_aa.hex_72.Thm_Formalism_HermitianLattices_FiltrationBoundaryCriterion_PfN_key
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.MergeGL2
open Formalism.LFunctionChainParameters Formalism.HermitianLattices
namespace Formalism.L2.GlobalTheoryTheory.MergeGL2
theorem _root_.solution : AnalyticEndTied := by
  obtain ⟨c', hc', h⟩ := analyticEndSel
  refine ⟨c', hc', fun ε A C₂ C₂' x₂ C₄ x₄ hε hε1 hA hC₂ hC₄ h1 h2 h3 => ?_⟩
  obtain ⟨x₀, hx₀⟩ := h ε A C₂ C₂' x₂ C₄ x₄ hε hε1 hA hC₂ hC₄ h1 h2 h3
  refine ⟨x₀, fun x hx D hD => ?_⟩
  have key : ∀ q d : ℕ, q = FiltrationCocycleLiftCriterion.qSel ε C₂' x → d = FiltrationCocycleLiftCriterion.dSel ε C₂' x →
      ∃ (_ : Fact q.Prime) (_ : Fact d.Prime), EndFor c' ε A C₂' x q d := by
    intro q d hq hd
    subst hq hd
    exact (hx₀ x hx).2
  exact key _ _ hD.1 hD.2
end Formalism.L2.GlobalTheoryTheory.MergeGL2
