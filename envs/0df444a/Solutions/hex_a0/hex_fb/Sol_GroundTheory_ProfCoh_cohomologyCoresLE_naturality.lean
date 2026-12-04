-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyCoresLE_naturality
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T09:11:39.753764+00:00
-- url     : https://prove2.me/submissions/54850139-6920-4002-a032-ae87e824c6bc

import Mathlib
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_e7.hex_8b.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality_QuotientToInvariantsFunctorPreservesZeroMorphism
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Definitions.hex_3c.hex_35.Def_GroundTheory_ProfiniteCohomology_LocalTateDuality_InjectiveCohomologyMapKummerSeqOpenFTwo
import Theorems.hex_52.hex_3f.Thm_GroundTheory_ProfCoh_cohomologyCores_naturality
import Theorems.hex_ef.hex_8b.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_comp
import Theorems.hex_55.hex_ff.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_congr
import Theorems.hex_26.hex_c7.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id_eq_cohomologyMap
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
open GroundTheory.ProfCoh.InjectiveKummerSupport
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B]
    (φ : A ⟶ B) {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ) :
    cohomologyCoresLE A h n ≫ cohomologyMap ((Rep.resFunctor (U : Subgroup G).subtype).map φ) n =
      cohomologyMap ((Rep.resFunctor (V : Subgroup G).subtype).map φ) n ≫
        cohomologyCoresLE B h n := by
  have h1 := cohomologyCores_naturality (openSubgroupOf U V)
    ((Rep.resFunctor (U : Subgroup G).subtype).map φ) n
  have h2 : cohomologyMap ((Rep.resFunctor (V : Subgroup G).subtype).map φ) n ≫
      cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from h)).toMonoidHom
        (continuous_subgroupOfEquivOfLe _) (resSubgroupOfInvHom _ B) n =
      cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from h)).toMonoidHom
        (continuous_subgroupOfEquivOfLe _) (resSubgroupOfInvHom _ A) n ≫
      cohomologyMap ((Rep.resFunctor ((V : Subgroup G).subgroupOf U).subtype).map
        ((Rep.resFunctor (U : Subgroup G).subtype).map φ)) n := by
    rw [← cohomologyMapAlong_id_eq_cohomologyMap, ← cohomologyMapAlong_id_eq_cohomologyMap,
      ← cohomologyMapAlong_comp, ← cohomologyMapAlong_comp]
    exact cohomologyMapAlong_congr _ _ _ _ (MonoidHom.ext fun _ => rfl) (fun _ => rfl) n
  rw [cohomologyCoresLE, cohomologyCoresLE, Category.assoc, h1, ← Category.assoc,
    ← Category.assoc, ← h2]
end GroundTheory.ProfCoh
