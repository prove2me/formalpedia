-- Prove2me | solution 1 for LateralTheory.E.RingCommutativity.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-02T14:24:10.511152+00:00
-- url     : https://prove2.me/submissions/a385f6a1-450a-497c-bc6c-7aa5c2f3944f

import Definitions.hex_f1.hex_09.Def_Development_EtaleCohomology_EtaleSheaves_TwPairExists
import Definitions.hex_45.hex_72.Def_Development_EtaleCohomology_EtaleSheaves_RingCommutativity
import Theorems.hex_ec.hex_d0.Thm_P2M_LateralTheory_Fix_CupProductTensor_ringComm__78cffbd00f9d


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open LateralTheory LateralTheory.E LateralTheory.E.RingCommutativity
namespace LateralTheory.E.RingCommutativity
theorem _root_.solution : LateralTheory.E.CupProductRingLaws.LeafRingComm := LateralTheory.Fix.CupProductTensor.ringComm'
end LateralTheory.E.RingCommutativity
