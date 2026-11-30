-- Prove2me | solution 1 for GlobalTheory.T.threshold_and_log_comparison
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:31:02.615352+00:00
-- url     : https://prove2.me/submissions/c911ad28-9425-4967-b447-c629635a48f6

import Mathlib
import Definitions.hex_a6.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThresholdAndLogComparison
import Definitions.hex_aa.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SlopeTestRemainingChoices
import Definitions.hex_6b.hex_9a.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_ComponentMean
import Definitions.hex_c9.hex_08.Def_Formalism_SharpRestriction_Divisibility_LatticeTransfer
import Definitions.hex_64.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThresholdAndLogComparisonStatement
import Theorems.hex_6d.hex_ba.Thm_GlobalTheory_Mean4_threshold_ge_and_rootDiscr_ge


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions Formalism.MainNotions.WeightThresholdDefs Filter Topology Classical GlobalTheory.FlagPoly GlobalTheory.FlagAr GlobalTheory.Mean4
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (D : D7) (Y : ShimX D.what₂.Tau), 2 < D.R.f * (Y.N - 1) → (∀ u g, WeightHyp Y u g → 48 ≤ bigB0 Y u g) ∧ 1 ≤ D.host.rdE ∧ ∀ B : ℝ, 1 ≤ B → Real.log B ≤ lg D B := by
  first | exact @GlobalTheory.Mean4.threshold_ge_and_rootDiscr_ge | exact GlobalTheory.Mean4.threshold_ge_and_rootDiscr_ge | (intros; apply GlobalTheory.Mean4.threshold_ge_and_rootDiscr_ge <;> assumption)
end _root_.GlobalTheory.T
