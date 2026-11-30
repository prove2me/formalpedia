-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyResLE_comp_cohomologyCoresLE
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:11:35.349378+00:00
-- url     : https://prove2.me/submissions/de1f094d-d625-40a3-a8c6-559afdae1de7

import Theorems.hex_8a.hex_4c.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_resSubgroupOfHom_comp
import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
import Theorems.hex_f0.hex_3f.Thm_GroundTheory_ProfCoh_cohomologyResLE_eq_cohomologyRes_comp
import Theorems.hex_7f.hex_a5.Thm_GroundTheory_ProfCoh_cohomologyRes_comp_cohomologyCores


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
variable [CompactSpace G] (C : Rep.{u} k G) [IsDiscreteRep C]
namespace GroundTheory.ProfCoh
theorem _root_.solution {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ) :
    cohomologyResLE C (show (V : Subgroup G) ≤ U from h) n ≫ cohomologyCoresLE C h n =
      (V : Subgroup G).relIndex U • 𝟙 _ := by
  rw [cohomologyResLE_eq_cohomologyRes_comp, cohomologyCoresLE, Category.assoc,
    (reassoc_of% @GroundTheory.ProfCoh.cohomologyMapAlong_resSubgroupOfHom_comp)]
  exact cohomologyRes_comp_cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype C) n
end GroundTheory.ProfCoh
