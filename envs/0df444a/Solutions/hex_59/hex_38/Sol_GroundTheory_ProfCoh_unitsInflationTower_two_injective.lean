-- Prove2me | solution 1 for GroundTheory.ProfCoh.unitsInflationTower_two_injective
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:10.752552+00:00
-- url     : https://prove2.me/submissions/44b8c6f2-a4f0-4961-be8f-baa4c2118e3a

import Mathlib
import Definitions.hex_f3.hex_e4.Def_GroundTheory_TateCohomology_InfRes
import Definitions.hex_af.hex_8d.Def_GroundTheory_ProfiniteCohomology_Colimit
import Definitions.hex_1f.hex_35.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_Brauer
import Definitions.hex_57.hex_27.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_IsZeroGroupCohomologyQuotientToInvariantsGalAdd
import Definitions.hex_d1.hex_2e.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflationDefs
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Theorems.hex_61.hex_85.Thm_GroundTheory_ProfCoh_map_two_injective_of_surjective
import Theorems.hex_29.hex_98.Thm_GroundTheory_ProfCoh_isZero_groupCohomology_one_ker_galUnits
import Theorems.hex_99.hex_17.Thm_GroundTheory_ProfCoh_unitsTowerHom_injective
import Theorems.hex_99.hex_38.Thm_GroundTheory_ProfCoh_exists_unitsTowerHom_eq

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
variable (K E F : Type u) [Field K] [Field E] [Field F] [Algebra K E] [Algebra K F] [Algebra E F]
  [IsScalarTower K E F] [Normal K E]
namespace GroundTheory.ProfCoh
theorem _root_.solution [FiniteDimensional K F] [IsGalois K F] :
    Function.Injective (unitsInflationTower K E F 2).hom :=
  map_two_injective_of_surjective _ (AlgEquiv.restrictNormalHom_surjective (F := K) (K₁ := E) F)
    (unitsTowerHom K E F) (unitsTowerHom_injective K E F) (exists_unitsTowerHom_eq K E F)
    (isZero_groupCohomology_one_ker_galUnits K E F)
end GroundTheory.ProfCoh
