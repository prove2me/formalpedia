-- Prove2me | solution 1 for Formalism.MainNotions.BridgeCSB.Pg_of_mem_nP
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T20:00:02.073415+00:00
-- url     : https://prove2.me/submissions/819418f4-f191-4a31-afbe-fc21d1fc1c15

import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_78.hex_63.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BridgeCSB
import Theorems.hex_0d.hex_44.Thm_Formalism_MainNotions_BridgeCSB_Pg_Pg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.style.haveILetI false
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeCSB
open Formalism.QuantumDeterminants Formalism.MainNotions.S Formalism.QuantumDeterminants.WeylGroupFacts
variable {k r : ℕ}
namespace Formalism.MainNotions.BridgeCSB
theorem _root_.solution {p q : ℕ} {Y : Mat k r} (hY : Y ∈ nP (k := k) (r := r) p) :
    Pg q Y = if p = q then Y else 0 := by
  obtain ⟨X, _, rfl⟩ := hY
  exact Pg_Pg p q X
end Formalism.MainNotions.BridgeCSB
