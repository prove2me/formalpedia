-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyCoresLE_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T21:09:51.722986+00:00
-- url     : https://prove2.me/submissions/cc3c86ab-7f3c-4586-8802-57546114d6de

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs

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
    cohomologyCoresLE C h n =
      cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from h)).toMonoidHom
          (continuous_subgroupOfEquivOfLe _) (resSubgroupOfInvHom _ C) n ≫
        cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype C) n :=
  rfl
end GroundTheory.ProfCoh
