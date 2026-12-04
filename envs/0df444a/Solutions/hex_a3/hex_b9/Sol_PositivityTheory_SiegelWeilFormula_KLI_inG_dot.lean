-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.KLI.inG_dot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T01:34:44.674611+00:00
-- url     : https://prove2.me/submissions/ae395f75-2ddb-4e39-a732-0f4979b745d7

import Definitions.hex_11.hex_7e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_LongWeylFunctional
import Definitions.hex_d2.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalOperatorBlocks_ContinuousWeightFactorUnitary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open MeasureTheory PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KLI
variable {m n : ℕ}
namespace PositivityTheory.SiegelWeilFormula.KLI
theorem _root_.solution {M : M2 n} (h : InG M) (z : Fin n ⊕ Fin n → ℂ) :
    star (M *ᵥ z) ⬝ᵥ (JJ n *ᵥ (M *ᵥ z)) = star z ⬝ᵥ (JJ n *ᵥ z) := by
  conv_rhs => rw [← h]
  rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]
end PositivityTheory.SiegelWeilFormula.KLI
