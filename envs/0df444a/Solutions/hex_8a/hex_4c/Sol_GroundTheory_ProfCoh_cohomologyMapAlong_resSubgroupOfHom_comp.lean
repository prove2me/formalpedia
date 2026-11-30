-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyMapAlong_resSubgroupOfHom_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T21:09:51.878705+00:00
-- url     : https://prove2.me/submissions/05bbe9da-fc04-48fc-86bb-9ce13fde0417

import Mathlib
import Definitions.hex_b1.hex_ca.Def_GroundTheory_ProfiniteCohomology_Shapiro
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Definitions.hex_70.hex_4f.Def_GroundTheory_ProfiniteCohomology_ClassFormations_CorestrictionDefs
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
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
variable {U V : Subgroup G} (h : V ≤ U) (A : Rep.{u} k G)
variable [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) :
    cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom
        (continuous_subgroupOfEquivOfLe_symm h) (resSubgroupOfHom h A) n ≫
      cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).toMonoidHom
        (continuous_subgroupOfEquivOfLe h) (resSubgroupOfInvHom h A) n = 𝟙 _ := by
  rw [← cohomologyMapAlong_comp]
  exact cohomologyMapAlong_eq_id _ _ (by ext; rfl) (fun _ => rfl) n
end GroundTheory.ProfCoh
