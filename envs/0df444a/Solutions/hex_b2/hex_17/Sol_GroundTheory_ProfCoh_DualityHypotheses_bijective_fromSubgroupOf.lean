-- Prove2me | solution 1 for GroundTheory.ProfCoh.DualityHypotheses.bijective_fromSubgroupOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T17:03:27.959315+00:00
-- url     : https://prove2.me/submissions/1e1f931c-b0f1-492b-8f8e-049fb057e17f

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
import Theorems.hex_8a.hex_49.Thm_GroundTheory_ProfCoh_bijective_cohomologyMapAlong_of_mulEquiv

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
omit [CompactSpace G]
namespace GroundTheory.ProfCoh.DualityHypotheses
theorem _root_.solution {U V : OpenSubgroup G} (hVU : V ≤ U) (C : Rep.{u} (ULift.{u} ℤ) G)
    [IsDiscreteRep C] (m : ℕ) : Function.Bijective (fromSubgroupOf hVU C m).hom :=
  bijective_cohomologyMapAlong_of_mulEquiv
    (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from hVU)).symm
    (continuous_subgroupOfEquivOfLe_symm (show (V : Subgroup G) ≤ U from hVU))
    (continuous_subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from hVU))
    (resSubgroupOfHom (show (V : Subgroup G) ≤ U from hVU) C)
    (resSubgroupOfInvHom (show (V : Subgroup G) ≤ U from hVU) C) (fun _ => rfl) (fun _ => rfl) m
end GroundTheory.ProfCoh.DualityHypotheses
