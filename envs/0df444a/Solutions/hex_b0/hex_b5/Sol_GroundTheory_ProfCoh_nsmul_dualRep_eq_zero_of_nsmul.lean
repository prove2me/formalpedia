-- Prove2me | solution 1 for GroundTheory.ProfCoh.nsmul_dualRep_eq_zero_of_nsmul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:31:37.877926+00:00
-- url     : https://prove2.me/submissions/201deb3a-00bf-4c21-8626-0da1658ced28

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b6.hex_48.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Primary

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {q : ℕ} {D M : Rep.{u} (ULift.{u} ℤ) G}
    (hM : ∀ m : M, q • m = 0) (f : dualRep D M) : q • f = 0 := by
  let f' : M →ₗ[ULift.{u} ℤ] D := f
  change q • f' = 0
  refine LinearMap.ext fun m => ?_
  rw [LinearMap.smul_apply, ← map_nsmul, hM, map_zero, LinearMap.zero_apply]
end GroundTheory.ProfCoh
