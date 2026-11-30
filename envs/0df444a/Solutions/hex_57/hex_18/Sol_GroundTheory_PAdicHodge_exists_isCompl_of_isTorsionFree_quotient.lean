-- Prove2me | solution 1 for GroundTheory.PAdicHodge.exists_isCompl_of_isTorsionFree_quotient
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T18:09:05.458752+00:00
-- url     : https://prove2.me/submissions/0c917f68-1973-47cc-97ff-383a0f8fc215

import Mathlib
import Definitions.hex_72.hex_96.Def_GroundTheory_PAdicHodge_SlopeBezout
import Theorems.hex_31.hex_c8.Thm_GroundTheory_PAdicHodge_isCompl_ker_range_of_comp_eq_id
import Theorems.hex_a6.hex_9d.Thm_GroundTheory_PAdicHodge_free_quotient_of_isTorsionFree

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
theorem _root_.solution : ∃ N' : Submodule R M, IsCompl N N' := by
  have := free_quotient_of_isTorsionFree N
  obtain ⟨l, hl⟩ := N.mkQ.exists_rightInverse_of_surjective N.range_mkQ
  refine ⟨LinearMap.range l, ?_⟩
  have := isCompl_ker_range_of_comp_eq_id N.mkQ l hl
  rwa [Submodule.ker_mkQ] at this
end GroundTheory.PAdicHodge
