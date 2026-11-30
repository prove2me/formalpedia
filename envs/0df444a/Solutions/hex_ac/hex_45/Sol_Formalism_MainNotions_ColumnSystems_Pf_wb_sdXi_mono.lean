-- Prove2me | solution 1 for Formalism.MainNotions.ColumnSystems.Pf.wb_sdXi_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:19:07.780425+00:00
-- url     : https://prove2.me/submissions/d3255535-f17d-432e-a5a1-02caf2b30351

import Definitions.hex_98.hex_a5.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_NotKept
import Definitions.hex_a2.hex_7b.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WdimUp
import Definitions.hex_17.hex_48.Def_Formalism_SharpRestriction_GrowthBounds_BinomialRatio_WtBound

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
theorem _root_.solution (r : ℕ) {a b : ℕ} (h : a ≤ b) : (sdXi r a : ℚ) ≤ (sdXi r b : ℚ) := by
  unfold sdXi
  exact_mod_cast Nat.choose_le_choose _ (by omega)
end Formalism.MainNotions.ColumnSystems.Pf
