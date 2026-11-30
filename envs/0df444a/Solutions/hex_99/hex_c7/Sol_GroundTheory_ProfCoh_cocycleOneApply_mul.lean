-- Prove2me | solution 1 for GroundTheory.ProfCoh.cocycleOneApply_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:35:36.711131+00:00
-- url     : https://prove2.me/submissions/7faac3c8-1eb8-4106-a3e8-c36e694b61f5

import Mathlib
import Definitions.hex_b2.hex_87.Def_GroundTheory_TateCohomology_ConjAction
import Definitions.hex_8b.hex_20.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_DegreeOne
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Theorems.hex_9d.hex_91.Thm_GroundTheory_ProfCoh_cochainsComplex_d_one_eq_zero_iff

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
open CategoryTheory groupCohomology
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable (A : Rep.{u} k G) [IsDiscreteRep A] (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (z : cocycles (Rep.res N.subtype A) 1) (a b : N) :
    cocycleOneApply A N z (a * b) = cocycleOneApply A N z a + A.ρ a (cocycleOneApply A N z b) :=
  (cochainsComplex_d_one_eq_zero_iff (Rep.res N.subtype A) _).1
    (iCycles_d_apply _ 1 2 z) a b
end GroundTheory.ProfCoh
