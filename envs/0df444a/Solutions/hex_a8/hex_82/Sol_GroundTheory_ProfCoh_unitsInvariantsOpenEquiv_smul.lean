-- Prove2me | solution 1 for GroundTheory.ProfCoh.unitsInvariantsOpenEquiv_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T09:05:53.736076+00:00
-- url     : https://prove2.me/submissions/4689ba50-99ed-419a-bffd-a463b131aa84

import Mathlib
import Definitions.hex_7a.hex_b7.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_H0IsoHomCohomologyClassZero
import Definitions.hex_6a.hex_fa.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_SubsingletonCohomologyOneGalUnitsSubgroupOf
import Definitions.hex_ca.hex_9b.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_AdditiveDefs
import Definitions.hex_28.hex_0e.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyKummer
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
open CategoryTheory IntermediateField
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
  {U V : OpenSubgroup Gal(Ksep/K)} (h : V ≤ U)
variable [((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).Normal]
omit [IsSepClosure K Ksep]
namespace GroundTheory.ProfCoh
theorem _root_.solution (g : (U : Subgroup Gal(Ksep/K)))
    (u : Additive (fixedField (V : Subgroup Gal(Ksep/K)))ˣ) :
    unitsInvariantsOpenEquiv h (fixedFieldConjHom h g • u) =
      invariantsConj (Rep.res (U : Subgroup Gal(Ksep/K)).subtype (galUnits.{0} K Ksep))
        ((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))) g (unitsInvariantsOpenEquiv h u) :=
  Subtype.ext (Additive.toMul.injective (Units.ext rfl))
end GroundTheory.ProfCoh
