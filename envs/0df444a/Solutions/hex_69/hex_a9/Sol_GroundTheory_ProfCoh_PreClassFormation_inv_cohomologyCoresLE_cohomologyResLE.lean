-- Prove2me | solution 1 for GroundTheory.ProfCoh.PreClassFormation.inv_cohomologyCoresLE_cohomologyResLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T21:31:28.267783+00:00
-- url     : https://prove2.me/submissions/13a70183-dbdc-4536-beba-7948306f30cc

import Mathlib
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Definitions.hex_73.hex_7a.Def_GroundTheory_ProfiniteCohomology_ClassFormations
import Definitions.hex_b2.hex_08.Def_GroundTheory_ProfiniteCohomology_ClassFormations_Corestriction
import Theorems.hex_5c.hex_6d.Thm_GroundTheory_ProfCoh_cohomologyCoresLE_cohomologyResLE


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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
open GroundTheory.ProfCoh.PreClassFormation
variable [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C] (F : PreClassFormation C)
  {U V : OpenSubgroup G} (hVU : V ≤ U)
namespace GroundTheory.ProfCoh.PreClassFormation
theorem _root_.solution (x : H2Open C U) :
    F.inv U ((cohomologyCoresLE C hVU 2).hom
        ((cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom x)) =
      F.inv V ((cohomologyResLE C (show (V : Subgroup G) ≤ U from hVU) 2).hom x) := by
  rw [cohomologyCoresLE_cohomologyResLE, map_nsmul, F.inv_res U V hVU x]
end GroundTheory.ProfCoh.PreClassFormation
