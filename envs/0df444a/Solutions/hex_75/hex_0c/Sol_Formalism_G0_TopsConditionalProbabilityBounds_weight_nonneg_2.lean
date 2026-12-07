-- Prove2me | solution 2 for Formalism.G0.TopsConditionalProbabilityBounds.weight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T09:16:33.087199+00:00
-- url     : https://prove2.me/submissions/06287c46-eb3a-425d-b8fd-06581e0fab0d

import Definitions.hex_b2.hex_c6.Def_Formalism_SubspaceCounting_TopsChoiceSecondBound
import Definitions.hex_7b.hex_9e.Def_Formalism_SubspaceCounting_SubspaceCountingProofs_TopsChoicePartC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.G0
open Formalism.G0.TopsConditionalProbabilityBounds
open Finset
theorem solution (n : ℕ) (δ : ℝ) (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1) (T : Finset ℕ) :
    0 ≤ δ ^ (T.card - 1) * (1 - δ) ^ (n - T.card) := by 
  first | positivity | (intros; positivity) | simp | simp_all | omega | linarith
