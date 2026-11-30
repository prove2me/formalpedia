-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.nk_sdXi_le_sd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T21:07:51.445833+00:00
-- url     : https://prove2.me/submissions/b56fac34-3ba3-4096-b483-f0bffeaa041d

import Definitions.hex_4c.hex_04.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_ThresholdStandardLarge
import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.ColumnSystems Formalism.MainNotions.ColumnSystems.Pf
open Formalism.MainNotions.G
namespace Formalism.MainNotions.ColumnSystems.Pf
theorem _root_.solution (m y : ℕ) (hm : 1 ≤ m) : sdXi m y ≤ sd m y := by
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, by omega⟩
  unfold sdXi sd
  have e1 : y + (n + 1) - 1 = y + n := by omega
  have e2 : n + 1 - 1 = n := by omega
  have e3 : y + (n + 1) = y + n + 1 := by omega
  rw [e1, e2, e3, Nat.choose_succ_succ]
  exact Nat.le_add_right _ _
end Formalism.MainNotions.ColumnSystems.Pf
