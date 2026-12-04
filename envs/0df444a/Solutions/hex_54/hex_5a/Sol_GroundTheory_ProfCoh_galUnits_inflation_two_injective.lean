-- Prove2me | solution 1 for GroundTheory.ProfCoh.galUnits_inflation_two_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T17:08:52.103474+00:00
-- url     : https://prove2.me/submissions/4bc102d2-332c-4cc2-83fe-9e583c4b42cf

import Mathlib
import Definitions.hex_23.hex_0b.Def_GroundTheory_ProfiniteCohomology_CyclicCupProf
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_b9.hex_68.Def_GroundTheory_ProfiniteCohomology_InflationRestriction
import Definitions.hex_e0.hex_da.Def_GroundTheory_ProfiniteCohomology_CyclicCupBrauer
import Theorems.hex_35.hex_b9.Thm_GroundTheory_ProfCoh_inflation_galUnits_eq
import Theorems.hex_39.hex_76.Thm_GroundTheory_ProfCoh_unitsInflation_fixedField_two_injective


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
open CategoryTheory groupCohomology GroundTheory.GroupCoh IntermediateField
variable {K L : Type} [Field K] [Field L] [Algebra K L] [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (U : OpenNormalSubgroup Gal(L/K)) :
    Function.Injective (inflation (galUnits.{0} K L) U 2).hom := by
  rw [inflation_galUnits_eq, ModuleCat.hom_comp, LinearMap.coe_comp]
  exact (unitsInflation_fixedField_two_injective U).comp
    ((ModuleCat.mono_iff_injective _).1 inferInstance)
end GroundTheory.ProfCoh
