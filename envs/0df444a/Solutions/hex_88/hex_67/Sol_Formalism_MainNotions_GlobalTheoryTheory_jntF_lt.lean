-- Prove2me | solution 1 for Formalism.MainNotions.GlobalTheoryTheory.jntF_lt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T12:49:57.069523+00:00
-- url     : https://prove2.me/submissions/7d1c7449-dab4-4e22-9366-ee98810a37ba

import Definitions.hex_aa.hex_72.Def_Formalism_SharpRestriction_GlobalSchurBounds_Joints
import Definitions.hex_e2.hex_92.Def_Formalism_SharpRestriction_GlobalSchurBounds_JointsF

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory
open Formalism.BasicNotions Formalism.MainNotions
namespace Formalism.MainNotions.GlobalTheoryTheory
theorem _root_.solution {a x : ℝ} (h : max 2 (a + 1) ≤ x) : a < x := by
  have h' := le_trans (le_max_right 2 (a + 1)) h
  linarith
end Formalism.MainNotions.GlobalTheoryTheory
