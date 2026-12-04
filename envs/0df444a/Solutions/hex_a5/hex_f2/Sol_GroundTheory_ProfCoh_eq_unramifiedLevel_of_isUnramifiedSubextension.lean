-- Prove2me | solution 1 for GroundTheory.ProfCoh.eq_unramifiedLevel_of_isUnramifiedSubextension
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T05:17:46.081512+00:00
-- url     : https://prove2.me/submissions/c816b77e-36db-47cf-b25b-46d9d1f2daaf

import Mathlib
import Definitions.hex_e1.hex_ee.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FinrankLeNatCardGroupCohomologyTwoGalUnits
import Definitions.hex_77.hex_ec.Def_GroundTheory_ProfiniteCohomology_GaloisCohomology_BrauerInflation
import Definitions.hex_3b.hex_87.Def_GroundTheory_LocalFields_SeparableClosure
import Definitions.hex_a7.hex_cb.Def_GroundTheory_LocalFields_MaximalUnramified
import Definitions.hex_f2.hex_ca.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantDefs
import Theorems.hex_74.hex_40.Thm_GroundTheory_LocalField_IsUnramifiedSubextension_eq_adjoin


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
open CategoryTheory IntermediateField GroundTheory.LocalField ValuativeRel
variable (F Ω : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field Ω] [Algebra F Ω] [IsSepClosure F Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution {E : IntermediateField F Ω}
    (hE : IsUnramifiedSubextension E) {n : ℕ+} (hn : Module.finrank F E = n) :
    E = unramifiedLevel F Ω n :=
  IsUnramifiedSubextension.eq_adjoin hE hn n.ne_zero (isPrimitiveRoot_unramifiedRoot F Ω n)
end GroundTheory.ProfCoh
