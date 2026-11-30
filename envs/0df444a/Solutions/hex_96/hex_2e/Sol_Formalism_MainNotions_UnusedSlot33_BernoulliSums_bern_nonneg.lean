-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot33.BernoulliSums.bern_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T22:00:26.852802+00:00
-- url     : https://prove2.me/submissions/4759acd1-23e1-4e28-8e1b-ab34f1e253be

import Mathlib
import Definitions.hex_66.hex_8b.Def_Formalism_SharpRestriction_GlobalSchurBounds_CMFieldLemmas
import Definitions.hex_b5.hex_56.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_BranchingInterlacingPairs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot33
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory Finset
open Formalism.MainNotions.UnusedSlot33.BernoulliSums
variable {α : Type*} [Fintype α]
namespace Formalism.MainNotions.UnusedSlot33.BernoulliSums
theorem _root_.solution {δ : ℝ} (h0 : 0 ≤ δ) (h1 : δ ≤ 1) (T : Finset α) : 0 ≤ bern δ T := by
  unfold bern
  exact mul_nonneg (pow_nonneg h0 _) (pow_nonneg (by linarith) _)
end Formalism.MainNotions.UnusedSlot33.BernoulliSums
