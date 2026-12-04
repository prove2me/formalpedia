-- Prove2me | solution 1 for GroundTheory.ProfCoh.brauerInvEquiv_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T06:23:28.722101+00:00
-- url     : https://prove2.me/submissions/090bd4d8-98e7-4bab-8d49-dffa94783f2e

import Mathlib
import Definitions.hex_7b.hex_51.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantLevels
import Definitions.hex_bb.hex_88.Def_GroundTheory_ProfiniteCohomology_CohomologyTwoIntAddEquivQZSymmApply
import Definitions.hex_03.hex_c4.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantSplit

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
  [ValuativeRel Ω] [TopologicalSpace Ω] [IsValuativeTopology Ω] [ValuativeExtension F Ω]
namespace GroundTheory.ProfCoh
theorem _root_.solution (x : galoisBrauerGroup F Ω) : brauerInvEquiv F Ω x = brauerInv F Ω x :=
  rfl
end GroundTheory.ProfCoh
