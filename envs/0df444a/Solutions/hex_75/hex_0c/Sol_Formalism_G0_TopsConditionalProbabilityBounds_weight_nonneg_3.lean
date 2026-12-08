-- Prove2me | solution 3 for Formalism.G0.TopsConditionalProbabilityBounds.weight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T13:00:22.755484+00:00
-- url     : https://prove2.me/submissions/86ceeecb-d246-4a24-aa68-3b5d82187fdf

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
  try intros
  first
  | positivity
  | norm_num
  | omega
  | linarith
  | nlinarith
  | (simp_all; first | positivity | linarith | omega | norm_num | nlinarith)
  | grind
  | (try unfold T.card; first | positivity | norm_num | omega | linarith | nlinarith | simp_all | grind)
