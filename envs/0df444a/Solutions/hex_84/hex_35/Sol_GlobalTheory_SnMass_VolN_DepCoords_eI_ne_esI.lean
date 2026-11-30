-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.eI_ne_esI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:31:42.466461+00:00
-- url     : https://prove2.me/submissions/afec026a-8128-4d2e-9186-8ad5669cd789

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Theorems.hex_09.hex_63.Thm_GlobalTheory_SnMass_VolN_DepCoords_eI_val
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
theorem _root_.solution (s t : Fin r) : eI k r s ≠ esI k r t := by
  intro h
  have := congrArg Fin.val h
  rw [eI_val, esI_val] at this
  have := s.isLt
  have := t.isLt
  omega
end GlobalTheory.SnMass.VolN.DepCoords
