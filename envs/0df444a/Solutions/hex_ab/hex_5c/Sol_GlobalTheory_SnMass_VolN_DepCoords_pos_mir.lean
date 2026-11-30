-- Prove2me | solution 1 for GlobalTheory.SnMass.VolN.DepCoords.pos_mir
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T04:25:13.866453+00:00
-- url     : https://prove2.me/submissions/b707ce77-6b90-4cdb-b806-cfd6f6c3caa1

import Mathlib
import Definitions.hex_68.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsVolData
import Definitions.hex_dc.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HasFlagDepthAtLeastOfFreeEntriesVanish
import Theorems.hex_a8.hex_7c.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_eI
import Theorems.hex_86.hex_78.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_esI
import Theorems.hex_c7.hex_47.Thm_GlobalTheory_SnMass_VolN_DepCoords_mir_wI
import Theorems.hex_b9.hex_40.Thm_GlobalTheory_SnMass_VolN_DepCoords_pos_eI
import Theorems.hex_88.hex_b1.Thm_GlobalTheory_SnMass_VolN_DepCoords_pos_wI
import Theorems.hex_f5.hex_b9.Thm_GlobalTheory_SnMass_VolN_DepCoords_pos_esI
import Theorems.hex_4f.hex_5c.Thm_GlobalTheory_SnMass_VolN_DepCoords_idx_cases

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
theorem _root_.solution (i : Fin (2 * r + k + 1)) : pos k r (mir k r i) + pos k r i = 2 * r := by
  rcases idx_cases i with ⟨a, rfl⟩ | ⟨j, rfl⟩ | ⟨a, rfl⟩
  · have := a.isLt
    rw [mir_eI, pos_esI, pos_eI]
    omega
  · rw [mir_wI, pos_wI]
    omega
  · have := a.isLt
    rw [mir_esI, pos_eI, pos_esI]
    omega
end GlobalTheory.SnMass.VolN.DepCoords
