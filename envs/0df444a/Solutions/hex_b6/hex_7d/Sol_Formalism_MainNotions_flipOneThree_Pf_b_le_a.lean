-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.b_le_a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T11:05:19.454057+00:00
-- url     : https://prove2.me/submissions/dcf74409-289d-4003-a196-b7694d955e7f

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
theorem _root_.solution {K : Cst} {CH : ℝ} {X : Dat} (B : Base K CH X) : X.b' ≤ X.a := by
  have hb : 0 ≤ X.b' := by linarith [B.hb8]
  have := mul_le_mul_of_nonneg_right (by linarith [B.hp25] : (1 : ℝ) ≤ X.p) hb
  linarith [B.hpa, B.haa]
end Formalism.MainNotions.flipOneThree.Pf
