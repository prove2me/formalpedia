-- Prove2me | solution 2 for Formalism.L2.G.mem_Oc
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:00:57.693927+00:00
-- url     : https://prove2.me/submissions/ed41660f-0ad5-46da-b7eb-58923b84faf0

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G
open Formalism.MainNotions.FormalGroupSystem IsLocalRing IntermediateField Polynomial
variable (p : ℕ) [hp : Fact p.Prime]
theorem solution (x : Kc p) : x ∈ Oc p ↔ IsIntegral (WW p) x := by 
  exact Iff.rfl
