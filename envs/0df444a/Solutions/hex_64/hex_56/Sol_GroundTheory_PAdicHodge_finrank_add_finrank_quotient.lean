-- Prove2me | solution 1 for GroundTheory.PAdicHodge.finrank_add_finrank_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T02:21:47.008647+00:00
-- url     : https://prove2.me/submissions/aa13496e-ad5e-428f-8c5e-55961adaa60f

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.PAdicHodge
open Module Submodule
variable {R : Type*} [CommRing R] [IsDomain R]
variable {M : Type*} [AddCommGroup M] [Module R M]
namespace GroundTheory.PAdicHodge
theorem _root_.solution [Module.Finite R M] (N : Submodule R M) :
    finrank R N + finrank R (M ⧸ N) = finrank R M := by
  rw [add_comm]
  exact N.finrank_quotient_add_finrank
end GroundTheory.PAdicHodge
