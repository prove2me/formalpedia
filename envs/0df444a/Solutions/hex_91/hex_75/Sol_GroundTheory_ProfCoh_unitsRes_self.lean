-- Prove2me | solution 1 for GroundTheory.ProfCoh.unitsRes_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-04T05:18:11.836673+00:00
-- url     : https://prove2.me/submissions/e6d72169-2989-49a2-a503-079e81dc8a76

import Mathlib
import Definitions.hex_f2.hex_ca.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantDefs
import Definitions.hex_7b.hex_51.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_InvariantLevels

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
variable (K M : Type) [Field K] [Field M] [Algebra K M]
namespace GroundTheory.ProfCoh
theorem _root_.solution (n : ℕ) : unitsRes K K M n = 𝟙 _ := by
  rw [unitsRes, ← groupCohomology.map_id]
  exact groupCohomology.map_congr (by ext; rfl) rfl n
end GroundTheory.ProfCoh
