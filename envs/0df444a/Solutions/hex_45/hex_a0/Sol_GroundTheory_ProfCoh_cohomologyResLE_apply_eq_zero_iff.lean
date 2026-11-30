-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyResLE_apply_eq_zero_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T08:29:19.811671+00:00
-- url     : https://prove2.me/submissions/918508f8-ea1b-4244-a60b-d3bf0fbe0c66

import Mathlib
import Definitions.hex_59.hex_9b.Def_GroundTheory_ProfiniteCohomology_ClassFormationDefs
import Definitions.hex_22.hex_eb.Def_GroundTheory_ProfiniteCohomology_ClassFormations_IsIsoCohomologyMapAlongResSubgroupOfHom
import Theorems.hex_f0.hex_3f.Thm_GroundTheory_ProfCoh_cohomologyResLE_eq_cohomologyRes_comp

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
variable {U V : Subgroup G} (h : V ≤ U)
variable (A : Rep.{u} k G)
variable [IsDiscreteRep A]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) (x : cohomology (Rep.res U.subtype A) n) :
    (cohomologyResLE A h n).hom x = 0 ↔
      (cohomologyRes (Rep.res U.subtype A) (V.subgroupOf U) n).hom x = 0 := by
  rw [cohomologyResLE_eq_cohomologyRes_comp, ModuleCat.hom_comp, LinearMap.comp_apply]
  have hinj : Function.Injective (cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe h).symm.toMonoidHom
      (continuous_subgroupOfEquivOfLe_symm h) (resSubgroupOfHom h A) n).hom :=
    (ModuleCat.mono_iff_injective _).1 inferInstance
  exact ⟨fun hx => hinj (by rw [hx, map_zero]), fun hx => by rw [hx, map_zero]⟩
end GroundTheory.ProfCoh
