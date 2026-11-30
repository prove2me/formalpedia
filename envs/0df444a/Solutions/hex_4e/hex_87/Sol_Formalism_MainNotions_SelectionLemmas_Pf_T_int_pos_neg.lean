-- Prove2me | solution 1 for Formalism.MainNotions.SelectionLemmas.Pf.T.int_pos_neg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T21:47:11.743476+00:00
-- url     : https://prove2.me/submissions/6529e380-fb62-4408-991c-c1480ac23cd3

import Definitions.hex_29.hex_6f.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_NegDminusLeMu
import Definitions.hex_98.hex_a0.Def_Formalism_SharpRestriction_GrowthBounds_SegmentDegree_TypicalPathOrdersSmall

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
namespace Formalism.MainNotions.SelectionLemmas.Pf.T
theorem _root_.solution (x : ℤ) : x = max x 0 - max (-x) 0 := by
  rcases le_total 0 x with h | h
  · rw [max_eq_left h, max_eq_right (by linarith)]; ring
  · rw [max_eq_right h, max_eq_left (by linarith)]; ring
end Formalism.MainNotions.SelectionLemmas.Pf.T
