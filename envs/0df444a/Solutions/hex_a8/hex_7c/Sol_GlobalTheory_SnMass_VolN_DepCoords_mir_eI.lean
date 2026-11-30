-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.mir_eI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:15:55.251942+00:00
-- url     : https://prove2.me/submissions/ece47d28-b7b0-49f3-8793-19465b7d9d93

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Theorems.hex_5c.hex_79.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_val_out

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
theorem _root_.solution (a : Fin r) : mir k r (eI k r a) = esI k r a := by
  have ha := a.isLt
  have he : (eI k r a).val = a.val := by rfl
  have hs : (esI k r a).val = 2 * r + k - a.val := by rfl
  apply Fin.ext
  rw [mir_val_out (by omega), he, hs]
end GlobalTheory.SnMass.VolN.DepCoords
