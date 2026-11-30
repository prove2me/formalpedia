-- Prove2me | solution 1 for Formalism.MainNotions.FamCore.one_le_J
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T20:01:41.837774+00:00
-- url     : https://prove2.me/submissions/4fc06f87-decc-42d5-ae62-4dea921583fb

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
theorem _root_.solution {eps : ℝ} (Fm : FamCore eps) : 1 ≤ Fm.J := by
  obtain ⟨i⟩ := Fm.Ix_zero
  rw [← Fm.L_J 0 i]
  exact (Fm.L 0 i).sc.one_le_J
end FamCore
end Formalism.MainNotions
