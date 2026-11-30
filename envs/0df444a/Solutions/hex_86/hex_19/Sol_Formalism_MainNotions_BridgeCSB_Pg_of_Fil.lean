-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.Pg_of_Fil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T12:14:56.278268+00:00
-- url     : https://prove2.me/submissions/fd70a873-ea8e-4d55-aa83-750d9efe9fae

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution {p : ℕ} {M : Mat k r} (h : Fil (p + 1) M) : Pg p M = 0 := by
  ext i j
  unfold Pg
  split_ifs with e
  · exact h i j (by omega)
  · rfl
end Formalism.MainNotions.BridgeCSB
