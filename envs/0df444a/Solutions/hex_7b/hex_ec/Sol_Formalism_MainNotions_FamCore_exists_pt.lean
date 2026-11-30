-- Prove2me | solution 1 for Formalism.MainNotions.FamCore.exists_pt
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:28:17.882512+00:00
-- url     : https://prove2.me/submissions/662e6d62-526b-4a6b-89f5-02b1db693350

import Definitions.hex_8c.hex_46.Def_Formalism_SharpRestriction_DFam
import Definitions.hex_32.hex_eb.Def_Formalism_SharpRestriction_FamCore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions NumberField
namespace Formalism.MainNotions
namespace FamCore
theorem _root_.solution {eps : ℝ} (Fm : FamCore eps) (y : ℝ) : ∃ x, y ≤ x ∧ Fm.x1 < x ∧ x ∈ Fm.Win ∧ Nonempty (Fm.Ix x) := by
  obtain ⟨x, hx, hyx⟩ := Fm.Win_unb (max y (Fm.x1 + 1))
  have h1 := le_max_left y (Fm.x1 + 1)
  have h2 := le_max_right y (Fm.x1 + 1)
  exact ⟨x, le_trans h1 hyx, by linarith, hx, Fm.Ix_win x hx⟩
end FamCore
end Formalism.MainNotions
