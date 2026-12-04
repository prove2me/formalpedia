-- Prove2me | solution 1 for GroundTheory.ProfCoh.cohomologyRes_subgroupOf_surjective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T08:40:29.105421+00:00
-- url     : https://prove2.me/submissions/b7f6cdd0-43d6-4472-a518-ea84e64be88c

import Mathlib
import Definitions.hex_00.hex_dc.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_ConjAction
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_cf.hex_a7.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Kummer
import Definitions.hex_6a.hex_fa.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_SubsingletonCohomologyOneGalUnitsSubgroupOf
import Theorems.hex_f0.hex_3f.Thm_GroundTheory_ProfCoh_cohomologyResLE_eq_cohomologyRes_comp
import Theorems.hex_13.hex_02.Thm_P2M_UpperTheory_Reformulated_B_AdicCompleteRootExistence_exists_root_of_dvd__8130b8fccf10
import Theorems.hex_c8.hex_a1.Thm_P2M_UpperTheory_Reformulated_B_CyclicSubtraction_apply_eq_of_cycSub_eq_zero__fe379387d69c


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
  [CompactSpace G] {C : Rep.{u} k G} [IsDiscreteRep C]
omit [CompactSpace G]
namespace GroundTheory.ProfCoh
theorem _root_.solution {U V : OpenSubgroup G} (h : V ≤ U) (n : ℕ)
    (hs : Function.Surjective (cohomologyResLE C (show (V : Subgroup G) ≤ U from h) n).hom) :
    Function.Surjective
      (cohomologyRes (Rep.res (U : Subgroup G).subtype C) ((V : Subgroup G).subgroupOf U) n).hom := by
  intro y
  set e := cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from h)).symm.toMonoidHom
    (continuous_subgroupOfEquivOfLe_symm _) (resSubgroupOfHom (show (V : Subgroup G) ≤ U from h) C) n
  have he : Function.Injective e.hom := (ModuleCat.mono_iff_injective _).1 inferInstance
  obtain ⟨x, hx⟩ := hs (e.hom y)
  refine ⟨x, he ?_⟩
  rw [← hx, cohomologyResLE_eq_cohomologyRes_comp]
  rfl
end GroundTheory.ProfCoh
