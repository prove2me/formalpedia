-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.sg_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T04:22:47.301133+00:00
-- url     : https://prove2.me/submissions/ef609b73-1760-4232-b483-bf05614af045

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish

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
open Formalism.QuantumDeterminants GlobalTheory.SnMass GlobalTheory.SnMass.VolN
open GlobalTheory GlobalTheory.SnMass GlobalTheory.SnMass.VolN GlobalTheory.SnMass.VolN.DepCoords
variable {k r : ℕ}
namespace GlobalTheory.SnMass.VolN.DepCoords
theorem _root_.solution (i : Fin (2 * r + k + 1)) : sg k r i ≠ 0 := by
  unfold sg
  split_ifs <;> norm_num
end GlobalTheory.SnMass.VolN.DepCoords
