-- Prove2me | solution 1 for GroundTheory.PAdicHodge.free_quotient_of_isTorsionFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T17:49:46.141288+00:00
-- url     : https://prove2.me/submissions/38b84911-7046-4fb9-90c6-55fb6f5d1d64

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Theorems.hex_45.hex_ee.Thm_GroundTheory_PAdicHodge_free_of_finite_of_isTorsionFree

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
variable {R : Type*} [CommRing R] [IsDomain R] [IsBezout R]
variable {M : Type*} [AddCommGroup M] [Module R M] [Module.Finite R M]
variable (N : Submodule R M) [IsTorsionFree R (M ⧸ N)]
namespace GroundTheory.PAdicHodge
theorem _root_.solution : Module.Free R (M ⧸ N) :=
  free_of_finite_of_isTorsionFree
end GroundTheory.PAdicHodge
