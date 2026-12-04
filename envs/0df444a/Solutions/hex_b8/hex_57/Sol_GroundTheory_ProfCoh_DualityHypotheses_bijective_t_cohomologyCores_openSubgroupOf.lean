-- Prove2me | solution 1 for GroundTheory.ProfCoh.DualityHypotheses.bijective_t_cohomologyCores_openSubgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T05:48:50.401195+00:00
-- url     : https://prove2.me/submissions/a1a1cf49-080c-4a18-ab00-54ccf2edac69

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
import Theorems.hex_b2.hex_17.Thm_GroundTheory_ProfCoh_DualityHypotheses_bijective_fromSubgroupOf
import Theorems.hex_0e.hex_d8.Thm_GroundTheory_ProfCoh_DualityHypotheses_t_cohomologyCores_openSubgroupOf

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : ℕ} {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
open GroundTheory.ProfCoh.DualityHypotheses
variable (H : DualityHypotheses n D)
include H
namespace GroundTheory.ProfCoh.DualityHypotheses
theorem _root_.solution (U V : OpenSubgroup G) (hVU : V ≤ U) :
    Function.Bijective ((H.t U).toAddMonoidHom.comp
      (cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype D) 2).hom.toAddMonoidHom) := by
  have hfun : ⇑((H.t U).toAddMonoidHom.comp
      (cohomologyCores (openSubgroupOf U V) (Rep.res (U : Subgroup G).subtype D) 2).hom.toAddMonoidHom) =
      (H.t V) ∘ (fromSubgroupOf hVU D 2).hom := by
    funext z
    exact H.t_cohomologyCores_openSubgroupOf U V hVU z
  rw [hfun]
  exact (H.t V).bijective.comp (bijective_fromSubgroupOf hVU D 2)
end GroundTheory.ProfCoh.DualityHypotheses
