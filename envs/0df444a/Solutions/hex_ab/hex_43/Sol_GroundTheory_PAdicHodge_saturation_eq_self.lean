-- Prove2me | solution 1 for GroundTheory.PAdicHodge.saturation_eq_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T12:30:32.225698+00:00
-- url     : https://prove2.me/submissions/345cb0ea-a49d-431a-bbfd-9e858f5fa9b5

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Theorems.hex_fe.hex_ac.Thm_GroundTheory_PAdicHodge_saturation_eq_self_iff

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
variable {N N₁ N₂ : Submodule R M}
namespace GroundTheory.PAdicHodge
theorem _root_.solution [IsTorsionFree R (M ⧸ N)] : saturation N = N :=
  saturation_eq_self_iff.mpr inferInstance
end GroundTheory.PAdicHodge
