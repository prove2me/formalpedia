-- Prove2me | solution 1 for GroundTheory.PAdicHodge.free_of_isTorsionFree_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T20:06:42.088583+00:00
-- url     : https://prove2.me/submissions/427c74ce-3f21-4a7f-89aa-59920622b4a4

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Theorems.hex_45.hex_ee.Thm_GroundTheory_PAdicHodge_free_of_finite_of_isTorsionFree
import Theorems.hex_69.hex_1a.Thm_GroundTheory_PAdicHodge_finite_of_isTorsionFree_quotient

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
theorem _root_.solution [IsTorsionFree R M] : Module.Free R N := by
  have := finite_of_isTorsionFree_quotient N
  exact free_of_finite_of_isTorsionFree
end GroundTheory.PAdicHodge
