-- Prove2me | solution 1 for GroundTheory.ProfCoh.brauerInflation_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:39:21.307043+00:00
-- url     : https://prove2.me/submissions/14ffce66-8928-46dc-b676-b01899c3f86e

import Mathlib
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_d1.hex_2e.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflationDefs
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Theorems.hex_39.hex_76.Thm_GroundTheory_ProfCoh_unitsInflation_fixedField_two_injective
import Theorems.hex_69.hex_ac.Thm_GroundTheory_ProfCoh_unitsInflation_two_injective_of_eq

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
open CategoryTheory Limits groupCohomology IntermediateField
universe u
variable {K L : Type u} [Field K] [Field L] [Algebra K L] [IsGalois K L]
namespace GroundTheory.ProfCoh
theorem _root_.solution (E : IntermediateField K L) [FiniteDimensional K E]
    [Normal K E] : Function.Injective (brauerInflation E).hom := by
  have : Algebra.IsSeparable K E := Algebra.isSeparable_tower_bot_of_isSeparable K E L
  have : IsGalois K E := ⟨⟩
  let E' : FiniteGaloisIntermediateField K L := { toIntermediateField := E }
  exact unitsInflation_two_injective_of_eq
    (congrArg FiniteGaloisIntermediateField.toIntermediateField
      (fixedFiniteGalois_fixingOpenNormalSubgroup E'))
    (unitsInflation_fixedField_two_injective (fixingOpenNormalSubgroup E'))
end GroundTheory.ProfCoh
