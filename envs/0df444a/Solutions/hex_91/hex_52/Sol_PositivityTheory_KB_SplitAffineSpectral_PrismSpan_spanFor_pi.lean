-- Prove2me | solution 1 for PositivityTheory.KB.SplitAffineSpectral.PrismSpan.spanFor_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:11:49.906159+00:00
-- url     : https://prove2.me/submissions/1d653149-5a12-4697-8d9f-4bd7814997cd

import Definitions.hex_56.hex_81.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanStep
import Definitions.hex_47.hex_50.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_AffineSplittingSpan_SpanForSubsingleton
import Theorems.hex_70.hex_41.Thm_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_spanFor_subsingleton
import Theorems.hex_1e.hex_c2.Thm_P2M_PositivityTheory_KB_SplitAffineSpectral_PrismSpan_WData_step__de5f9776b825


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.SplitAffineSpectral PositivityTheory.KB.SplitAffineSpectral.PrismSpan
open PositivityTheory.KB.SplitAffineSpectral
namespace PositivityTheory.KB.SplitAffineSpectral.PrismSpan
theorem _root_.solution : ∀ N : ℕ, SpanFor (Multiplicative (Fin N → ℤ))
  | 0 => spanFor_subsingleton _
  | N + 1 => (zdata N).step' (solution N)
end PositivityTheory.KB.SplitAffineSpectral.PrismSpan
