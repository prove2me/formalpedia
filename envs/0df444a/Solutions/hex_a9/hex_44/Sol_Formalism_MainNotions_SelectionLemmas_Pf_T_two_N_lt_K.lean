-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.T.two_N_lt_K
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:07:36.019543+00:00
-- url     : https://prove2.me/submissions/38c39c1f-83a2-47cf-863d-c76b96c9d399

import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_f3.hex_93.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_WindowSmall

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SelectionLemmas Formalism.MainNotions.SelectionLemmas.Pf Formalism.MainNotions.SelectionLemmas.Pf.T
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas
variable {N r K : ℕ}
variable {n0 : ℕ} {LL : Letters (Fin N)} {B : Fin N → ℕ} {od : Fin N → Fin N} {bb : Fin N → ℝ} {a La : ℝ} {p : ℕ}
namespace Formalism.MainNotions.SelectionLemmas.Pf.T
theorem _root_.solution (H : HypT N n0 r K LL B od bb a La p) : 2 * N < K := by
  have h := H.H4
  have hr := H.r1
  have hk : (0 : ℝ) < ((r + K : ℕ) : ℝ) := by
    have : 0 < r + K := by omega
    exact_mod_cast this
  have : (2 * N : ℝ) < (K : ℝ) := by linarith
  exact_mod_cast this
end Formalism.MainNotions.SelectionLemmas.Pf.T
