-- Prove2me | solution 1 for Formalism.L2.G.gK_alg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T09:47:46.736911+00:00
-- url     : https://prove2.me/submissions/a7d40102-7b43-4bc0-828a-0e6fd8c6b3f4

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_64.hex_8b.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_CharZeroWittQuadratic
import Definitions.hex_70.hex_93.Def_Formalism_LocalToGlobal_GroupLattices_PerfectRings_IntermediateMapWittQuadratic
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
variable (n : ℕ)
namespace Formalism.L2.G
theorem _root_.solution (z : OO p n) : gK p n (algebraMap (OO p n) (KO p n) z) = gO p n z := by
  unfold gK
  exact IsFractionRing.lift_algebraMap _ _
end Formalism.L2.G
