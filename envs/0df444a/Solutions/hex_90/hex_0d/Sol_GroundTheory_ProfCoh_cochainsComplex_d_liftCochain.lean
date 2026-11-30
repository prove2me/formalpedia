-- Prove2me | solution 1 for GroundTheory.ProfCoh.cochainsComplex_d_liftCochain
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T21:33:45.762677+00:00
-- url     : https://prove2.me/submissions/a6a93135-ea54-4199-b8ff-04aad95544d8

import Mathlib
import Definitions.hex_13.hex_9f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_CohomologyResMemCohomologyConjInvariants
import Definitions.hex_a3.hex_c4.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_Coinduced
import Definitions.hex_5d.hex_4d.Def_GroundTheory_ProfiniteCohomology_Bridge
import Definitions.hex_52.hex_4f.Def_GroundTheory_ProfiniteCohomology_InflationRestriction_TransgressionLift
import Theorems.hex_19.hex_dc.Thm_GroundTheory_ProfCoh_cochainsComplex_d_one_apply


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
open CategoryTheory
universe u
variable {k G : Type u} [CommRing k] [Group G]
variable [TopologicalSpace G] [IsTopologicalGroup G] (A : Rep.{u} k G) [IsDiscreteRep A]
  (N : Subgroup G) [N.Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution {y : G → A} (hy : IsLocallyConstant y) (g : Fin 2 → G) :
    (((cochainsComplex A).d 1 2).hom (liftCochain A hy)).1 g = tgDiff A y (g 0) (g 1) := by
  rw [cochainsComplex_d_one_apply]
  rfl
end GroundTheory.ProfCoh
