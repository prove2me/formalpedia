-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.mir_esI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:15:55.927191+00:00
-- url     : https://prove2.me/submissions/388f7369-3e79-4d03-94d3-023678658b20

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
theorem _root_.solution (a : Fin r) : mir k r (esI k r a) = eI k r a := by
  have ha := a.isLt
  have he : (eI k r a).val = a.val := by rfl
  have hs : (esI k r a).val = 2 * r + k - a.val := by rfl
  apply Fin.ext
  rw [mir_val_out (by omega), he, hs]
  omega
end GlobalTheory.SnMass.VolN.DepCoords
