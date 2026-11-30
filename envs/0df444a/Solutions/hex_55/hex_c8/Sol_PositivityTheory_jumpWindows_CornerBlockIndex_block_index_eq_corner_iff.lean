-- Prove2me | solution 1 for PositivityTheory.jumpWindows.CornerBlockIndex.block_index_eq_corner_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T23:49:09.594187+00:00
-- url     : https://prove2.me/submissions/79e6bf78-60d8-4f9d-9324-443acdd24a44

import Definitions.hex_af.hex_8a.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_RowS
import Definitions.hex_ae.hex_1f.Def_Development_WeilBound_CoreStatements_PublishedTheorems_SmoothVectorEstimates_BlockIndexEqCornerIff
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix GlobalTheory.CuspGeneric Topology
open scoped ContDiff
open PositivityTheory PositivityTheory.jumpWindows PositivityTheory.jumpWindows.CornerBlockIndex
variable {ι : Type} {a m : ℕ}
namespace PositivityTheory.jumpWindows.CornerBlockIndex
theorem _root_.solution (hm : m + 1 < a) (t : UnipotentBlockColumnIndex a (m + 1) (m + 1)) : t = t0 hm ↔ t.1.1 = mm hm := by
  constructor
  · rintro rfl; rfl
  · intro h
    apply Subtype.ext
    apply Prod.ext h
    apply Fin.ext
    obtain ⟨-, h1, h2⟩ := t.2
    show (t.1.2 : ℕ) = m + 1
    omega
end PositivityTheory.jumpWindows.CornerBlockIndex
