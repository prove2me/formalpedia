-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.mir_val_out
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:16:26.194915+00:00
-- url     : https://prove2.me/submissions/701c2a53-2593-40c8-86fe-81826136eecd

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
theorem _root_.solution {i : Fin (2 * r + k + 1)} (h : i.val < r ∨ r + k < i.val) :
    (mir k r i).val = 2 * r + k - i.val := by
  unfold mir
  rw [if_pos h]
end GlobalTheory.SnMass.VolN.DepCoords
