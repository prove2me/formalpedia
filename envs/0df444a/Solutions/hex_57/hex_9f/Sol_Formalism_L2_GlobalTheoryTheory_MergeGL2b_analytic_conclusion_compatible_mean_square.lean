-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2b.analytic_conclusion_compatible_mean_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T13:12:02.913282+00:00
-- url     : https://prove2.me/submissions/2e776d17-d63f-4d30-97d4-ea8868a4effd

import Definitions.hex_3e.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
import Definitions.hex_5b.hex_a8.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountAllStatement
import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareOfPrimeNumberTheorem
import Definitions.hex_88.hex_6c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareWeakOfPrimeNumberTheorem
import Definitions.hex_4f.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionCompatibleMeanSquare
import Theorems.hex_78.hex_9e.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2b_analyticEndFinalTied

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
theorem _root_.solution :
    ∃ c' : ℝ, 0 < c' ∧ ∀ ε A x₄ : ℝ, 0 < ε → ε ≤ 1 → 0 < A → WeakMeanSquareEstimates.MeanSquareHypW ε 36 x₄ →
      ∃ x₀ : ℝ, ∀ x : ℝ, x₀ ≤ x → ∀ D : Formalism.BasicNotions.D7, FiltrationCocycleLiftCriterion.QDTied D x ε CVal0 →
        ∃ (_ : Fact D.host.q.Prime) (_ : Fact D.host.d.Prime), EndFor c' ε A CVal0 x D.host.q D.host.d := by
  obtain ⟨c', hc', h⟩ := analyticEndFinalTied
  exact ⟨c', hc', fun ε A x₄ hε hε1 hA hM => h ε A 36 x₄ hε hε1 hA (by norm_num) hM⟩
end Formalism.L2.GlobalTheoryTheory.MergeGL2b
