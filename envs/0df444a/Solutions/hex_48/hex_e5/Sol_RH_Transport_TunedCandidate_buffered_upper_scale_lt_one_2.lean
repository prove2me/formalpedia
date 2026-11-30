-- Prove2me | solution 2 for RH.Transport.TunedCandidate.buffered_upper_scale_lt_one
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-05T23:17:14.632794+00:00
-- url     : https://prove2.me/submissions/006b4fff-c4f1-40dc-96b9-f9e937a749f6

import Definitions.hex_76.hex_10.Def_Transport_LocalBounds
import Definitions.hex_97.hex_bb.Def_Transport_SupportedMass
import Definitions.hex_c1.hex_8d.Def_Transport_TunedCandidate
import Theorems.hex_4b.hex_b8.Thm_RH_Transport_TunedCandidate_all_side_margins_pos

set_option autoImplicit false
open RH RH.Transport RH.Transport.TunedCandidate
open RH.Transport.LocalBounds
noncomputable section
namespace RH.Transport.TunedCandidate
theorem _root_.solution : h + zeta < 1 := by
  have hm := all_side_margins_pos SideCondition.bufferedUpperScale
  dsimp [sideMargin] at hm
  linarith
end RH.Transport.TunedCandidate
