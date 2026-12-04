-- Prove2me | solution 1 for GroundTheory.ProfCoh.DualityHypotheses.fromSubgroupOf_cupPairing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T07:30:09.865919+00:00
-- url     : https://prove2.me/submissions/a8e5c65a-3c23-447e-b071-5138bcf53ce3

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
import Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
import Theorems.hex_0a.hex_57.Thm_GroundTheory_ProfCoh_DualityHypotheses_resFunctor_map_zmodMulPairing_comp
import Theorems.hex_de.hex_5d.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_cohomologyMap
import Theorems.hex_03.hex_bf.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_resTensorHom_cup
import Theorems.hex_7e.hex_dd.Thm_GroundTheory_ProfCoh_cohomologyMap_cohomologyMapAlong
import Theorems.hex_8b.hex_6e.Thm_GroundTheory_ProfCoh_cupPairing_apply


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
theorem _root_.solution {U V : OpenSubgroup G} (hVU : V ≤ U) (hD : ∀ d : D, n • d = 0)
    (a : cohomology (zmodRep.{u} ((V : Subgroup G).subgroupOf U) n) 1)
    (b : cohomology (Rep.res ((V : Subgroup G).subgroupOf U).subtype
      (Rep.res (U : Subgroup G).subtype D)) 1) :
    fromSubgroupOf hVU D 2 (cupPairing (zmodMulPairing n (Rep.res ((V : Subgroup G).subgroupOf U).subtype
        (Rep.res (U : Subgroup G).subtype D)) hD) (show 1 + 1 = 2 from rfl) a b) =
      cupPairing (zmodMulPairing n (Rep.res (V : Subgroup G).subtype D) hD) (show 1 + 1 = 2 from rfl)
        (cohomologyMapAlong
          (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from hVU)).symm.toMonoidHom
          (continuous_subgroupOfEquivOfLe_symm _) (zmodSubgroupOfHom n hVU) 1 a)
        (fromSubgroupOf hVU D 1 b) := by
  rw [cupPairing_apply, cupPairing_apply, cohomologyMapAlong_cohomologyMap,
    resFunctor_map_zmodMulPairing_comp hVU hD, ← cohomologyMap_cohomologyMapAlong,
    cohomologyMapAlong_resTensorHom_cup]
end GroundTheory.ProfCoh.DualityHypotheses
