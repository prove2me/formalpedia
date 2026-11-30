-- Prove2me | solution 1 for LateralTheory.E.LeafNewtonPf.LeafNewton_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T20:06:05.874208+00:00
-- url     : https://prove2.me/submissions/4f3d9821-2e92-4c53-8745-2b2761b912d4

import Definitions.hex_c5.hex_13.Def_Development_EtaleCohomology_EtaleSheaves_InstCommRingR
import Definitions.hex_9d.hex_57.Def_Development_EtaleCohomology_EtaleSheaves_LeafNewtonPf
import Theorems.hex_e8.hex_b0.Thm_LateralTheory_E_LeafNewtonPf_part1
import Theorems.hex_87.hex_b5.Thm_LateralTheory_E_LeafNewtonPf_part2
import Theorems.hex_c6.hex_41.Thm_LateralTheory_E_LeafNewtonPf_part3

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PowerSeries
open LateralTheory LateralTheory.E LateralTheory.E.LeafNewtonPf
namespace LateralTheory.E.LeafNewtonPf
theorem _root_.solution : LateralTheory.E.D2.LeafNewton :=
  ⟨fun _ _ _ _ φ c h0 k => part1 φ c h0 k,
   fun _ _ c d e hc hd he k => part2 c d e hc hd he k,
   fun _ _ c x h0 h1 h2 k hk => part3 c x h0 h1 h2 k hk⟩
end LateralTheory.E.LeafNewtonPf
