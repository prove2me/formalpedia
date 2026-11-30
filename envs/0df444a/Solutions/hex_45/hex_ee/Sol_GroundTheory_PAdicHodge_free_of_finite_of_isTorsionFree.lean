-- Prove2me | solution 1 for GroundTheory.PAdicHodge.free_of_finite_of_isTorsionFree
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T17:34:33.600271+00:00
-- url     : https://prove2.me/submissions/812fc126-9d18-4566-86b6-cf402654cebe

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Theorems.hex_1f.hex_36.Thm_GroundTheory_PAdicHodge_exists_injective_linearMap_pi
import Theorems.hex_f8.hex_94.Thm_GroundTheory_PAdicHodge_free_of_injective_linearMap_pi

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
variable {M : Type*} [AddCommGroup M] [Module R M]
namespace GroundTheory.PAdicHodge
theorem _root_.solution [Module.Finite R M] [IsTorsionFree R M] :
    Module.Free R M := by
  obtain ⟨n, f, hf⟩ := exists_injective_linearMap_pi (R := R) (M := M)
  exact free_of_injective_linearMap_pi n M f hf
end GroundTheory.PAdicHodge
