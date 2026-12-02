-- Prove2me | solution 1 for GroundTheory.ProfCoh.twistInvariantsEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-02T11:06:40.850168+00:00
-- url     : https://prove2.me/submissions/5bddf90a-1d5b-4096-b860-8ad4c77c71d6

import Mathlib
import Definitions.hex_f8.hex_db.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_TwistDefs
import Definitions.hex_11.hex_f9.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyMapTensorRightMorCompCohomologyConj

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
open CategoryTheory MonoidalCategory
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (N : Subgroup G) (T M : Rep.{u} k G) [IsDiscreteRep T] [IsDiscreteRep M]
  (hM : ∀ (g : N) (m : M), M.ρ g m = m)
variable [N.Normal]
variable [CompactSpace N]
namespace GroundTheory.ProfCoh
theorem _root_.solution [Module.Free k M] [Module.Finite k M] (n : ℕ)
    (z : ((cohomologyConjRep T N n).tprod (quotientRep N M hM)).invariants) :
    (twistInvariantsEquiv N T M hM n z : cohomology (Rep.res N.subtype (T ⊗ M)) n) =
      twistResEquiv N T M hM n z :=
  rfl
end GroundTheory.ProfCoh
