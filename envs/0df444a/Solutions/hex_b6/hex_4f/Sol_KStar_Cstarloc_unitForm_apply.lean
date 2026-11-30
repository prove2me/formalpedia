-- Prove2me | solution 1 for KStar.Cstarloc.unitForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:31:36.941065+00:00
-- url     : https://prove2.me/submissions/75fb9b65-5135-4a27-a9ff-ae051ef49659

import Mathlib
import Definitions.hex_ed.hex_17.Def_Development_AutomorphicArithmetic_CyclotomicBounds_ClassNumberBounds_UnimodularGram_StarRingOfInvolution

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open KStar KStar.Cstarloc
variable {R : Type*} [CommRing R] [StarRing R] {M : Type*} [AddCommGroup M] [Module R M]
namespace KStar.Cstarloc
theorem _root_.solution (p q : R) : unitForm R p q = p * star q := rfl
end KStar.Cstarloc
