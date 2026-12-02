-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2b.analyticEndFinalTied
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T13:09:34.934155+00:00
-- url     : https://prove2.me/submissions/d88656ca-93a7-49a1-bcfe-b650aca0e362

import Definitions.hex_3e.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
import Definitions.hex_5b.hex_a8.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountAllStatement
import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareOfPrimeNumberTheorem
import Definitions.hex_88.hex_6c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareWeakOfPrimeNumberTheorem
import Definitions.hex_4f.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionCompatibleMeanSquare
import Theorems.hex_55.hex_ab.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2b_boxCount_pos
import Theorems.hex_4e.hex_b0.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_analyticEndTied
import Theorems.hex_73.hex_bf.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2_boxTail_CVal0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.MergeGL2b
open Formalism.LFunctionChainParameters Formalism.HermitianLattices Formalism.L2.GlobalTheoryTheory.MergeGL2
namespace Formalism.L2.GlobalTheoryTheory.MergeGL2b
theorem _root_.solution : AnalyticConclusionCompatible := by
  obtain ⟨c', hc', h⟩ := analyticEndTied
  refine ⟨c', hc', fun ε A C₄ x₄ hε hε1 hA hC₄ hM => ?_⟩
  obtain ⟨C₂, hC₂, h1⟩ := boxCount_pos
  obtain ⟨x₂, h2⟩ := boxTail_CVal0 ε hε hε1
  exact h ε A C₂ CVal0 x₂ C₄ x₄ hε hε1 hA hC₂ hC₄ h1 h2 hM
end Formalism.L2.GlobalTheoryTheory.MergeGL2b
