-- Prove2me | solution 1 for GroundTheory.ProfCoh.degZeroMap_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T17:41:38.917915+00:00
-- url     : https://prove2.me/submissions/ed014996-28c9-4824-a66a-ad75dadd9823

import Mathlib
import Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
import Definitions.hex_9d.hex_be.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k : Type u} [CommRing k]
namespace GroundTheory.ProfCoh
theorem _root_.solution (E : ModuleCat.{u} k) : degZeroMap (𝟙 E) = 𝟙 _ := by
  ext n : 1
  cases n with
  | zero => rfl
  | succ n => exact ModuleCat.hom_ext (LinearMap.ext fun _ => Subsingleton.elim _ _)
end GroundTheory.ProfCoh
