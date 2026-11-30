-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyResLE_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T08:10:05.745439+00:00
-- url     : https://prove2.me/submissions/7442101e-ae98-472f-92b0-172da84a9038

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Theorems.hex_55.hex_ff.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_congr
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp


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
variable {k G H K : Type u} [CommRing k] [Group G] [Group H] [Group K]
  [TopologicalSpace G] [TopologicalSpace H] [TopologicalSpace K]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [IsTopologicalGroup K]
variable (A : Rep.{u} k G) [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution {U V W : Subgroup G} (hVU : V ≤ U) (hWV : W ≤ V) (n : ℕ) :
    cohomologyResLE A hVU n ≫ cohomologyResLE A hWV n = cohomologyResLE A (hWV.trans hVU) n := by
  rw [cohomologyResLE, cohomologyResLE, cohomologyResLE, ← cohomologyMapAlong_comp]
  exact cohomologyMapAlong_congr _ _ _ _ rfl (fun _ => rfl) n
end GroundTheory.ProfCoh
