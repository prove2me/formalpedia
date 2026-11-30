-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.sg_esI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T14:34:24.552151+00:00
-- url     : https://prove2.me/submissions/c85e35d6-cef7-4142-b686-641c9424e5e7

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Theorems.hex_cf.hex_ad.Thm_GlobalTheory_SnMass_VolN_DepCoords_esI_val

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
theorem _root_.solution (a : Fin r) : sg k r (esI k r a) = 1 := by
  have ha := a.isLt
  have h : (esI k r a).val ≠ r + k := by rw [esI_val]; omega
  unfold sg
  rw [if_neg h]
end GlobalTheory.SnMass.VolN.DepCoords
