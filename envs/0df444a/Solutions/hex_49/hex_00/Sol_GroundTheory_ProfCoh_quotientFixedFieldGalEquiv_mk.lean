-- Prove2me | solution 1 for GroundTheory.ProfCoh.quotientFixedFieldGalEquiv_mk
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T09:07:55.112314+00:00
-- url     : https://prove2.me/submissions/b7a2b065-b223-4f21-a642-4a076a3c6d82

import Mathlib
import Definitions.hex_28.hex_0e.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyKummer
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_14.hex_77.Def_GroundTheory_ProfiniteCohomology_LocalEulerCharacteristic_CohomologyGal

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
open IntermediateField
variable {K Ksep : Type} [Field K] [Field Ksep] [Algebra K Ksep] [IsSepClosure K Ksep]
  {U V : OpenSubgroup Gal(Ksep/K)} (h : V ≤ U)
  [((V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))).Normal]
namespace GroundTheory.ProfCoh
theorem _root_.solution (g : (U : Subgroup Gal(Ksep/K))) :
    letI := (IntermediateField.inclusion (fixedField_le_fixedField h)).toRingHom.toAlgebra
    quotientFixedFieldGalEquiv h (g : (U : Subgroup Gal(Ksep/K)) ⧸
      (V : Subgroup Gal(Ksep/K)).subgroupOf (U : Subgroup Gal(Ksep/K))) = fixedFieldGalHom h g :=
  rfl
end GroundTheory.ProfCoh
