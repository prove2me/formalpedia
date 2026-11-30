-- Prove2me | solution 1 for GroundTheory.PAdicHodge.finite_of_isTorsionFree_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-27T19:01:32.972593+00:00
-- url     : https://prove2.me/submissions/33fb9485-4dac-4107-94bc-728919920b01

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Theorems.hex_57.hex_18.Thm_GroundTheory_PAdicHodge_exists_isCompl_of_isTorsionFree_quotient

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
theorem _root_.solution : Module.Finite R N := by
  obtain ⟨N', h⟩ := exists_isCompl_of_isTorsionFree_quotient N
  exact Module.Finite.equiv (Submodule.quotientEquivOfIsCompl N' N h.symm)
end GroundTheory.PAdicHodge
