-- Prove2me | solution 1 for GroundTheory.ProfCoh.brauerInvZ_cohomologyULiftIntAddEquiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:08:12.878394+00:00
-- url     : https://prove2.me/submissions/8fa8d54a-b0df-43c7-8bf6-24a071333657

import Mathlib
import Definitions.hex_f5.hex_fd.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolBridge
import Definitions.hex_e7.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormationAlt
import Definitions.hex_29.hex_e6.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolDefs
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
variable (K Ω : Type) [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]
  [Field Ω] [Algebra K Ω] [IsSepClosure K Ω]
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension K Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : galoisBrauerGroup K Ω) :
    brauerInvZ K Ω (cohomologyULiftIntAddEquiv (galUnits.{0} K Ω) 2 x) = brauerInv K Ω x :=
  congrArg (brauerInv K Ω) ((cohomologyULiftIntAddEquiv (galUnits.{0} K Ω) 2).symm_apply_apply x)
end GroundTheory.ProfCoh
