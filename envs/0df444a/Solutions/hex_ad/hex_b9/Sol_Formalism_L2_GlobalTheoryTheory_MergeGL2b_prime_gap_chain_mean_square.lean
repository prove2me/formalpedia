-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.MergeGL2b.prime_gap_chain_mean_square
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T13:16:46.442274+00:00
-- url     : https://prove2.me/submissions/081299e9-f582-46a5-9c49-531f027f7323

import Definitions.hex_3e.hex_63.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionOfProp25
import Definitions.hex_5b.hex_a8.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountAllStatement
import Mathlib
import Definitions.hex_1d.hex_1e.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareOfPrimeNumberTheorem
import Definitions.hex_88.hex_6c.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_MeanSquareWeakOfPrimeNumberTheorem
import Definitions.hex_4f.hex_60.Def_Formalism_LocalToGlobal_GlobalTheory_AnalyticConclusionCompatibleMeanSquare
import Theorems.hex_39.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_MergeGL2b_chain6AtFinal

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
    ∃ Cord : ℝ, 0 ≤ Cord ∧ ∀ eD eL A K cHH eK eW KW ε x₄ : ℝ, 0 < ε → ε < 1 / 4 → 0 < A →
      WeakMeanSquareEstimates.MeanSquareHypW ε 36 x₄ →
      ∃ x₁ : ℝ, ∀ x : ℝ, x₁ ≤ x → ∃ (_ : Fact (q1At ε x).Prime) (_ : Fact (dAt ε x).Prime),
        (CoreAt (q1At ε x) (dAt ε x) A Cord eD eL K cHH eK eW KW ε x →
          Formalism.Gz x ≤ x ^ ((1 : ℝ) / 2 + (eD + eL + 6) * ε)) := by
  obtain ⟨Cord, hC, h⟩ := chain6AtFinal
  exact ⟨Cord, hC, fun eD eL A K cHH eK eW KW ε x₄ hε hε4 hA hM =>
    h eD eL A K cHH eK eW KW ε 36 x₄ hε hε4 hA (by norm_num) hM⟩
end Formalism.L2.GlobalTheoryTheory.MergeGL2b
