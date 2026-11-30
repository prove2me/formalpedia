-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.lowb_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T13:10:59.194064+00:00
-- url     : https://prove2.me/submissions/09d19ee0-af06-4833-a679-a536d92ce0ea

import Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
import Definitions.hex_13.hex_84.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FourDepthLtConductorOfBounds

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {C₀ CH : ℝ} {X : Dat} (h : X.Hyp C₀ CH) : X.b' / 3 ≤ X.bl := by
  obtain ⟨-, -, -, -, -, -, -, -, hb, -, hbu, -, hIb2, -⟩ := h
  linarith
end Formalism.MainNotions.flipOneThree.Pf
