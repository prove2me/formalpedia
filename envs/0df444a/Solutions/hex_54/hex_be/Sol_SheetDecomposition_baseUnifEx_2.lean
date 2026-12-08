-- Prove2me | solution 2 for SheetDecomposition.baseUnifEx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T00:12:34.722402+00:00
-- url     : https://prove2.me/submissions/8422de90-d906-4e32-985e-5d86ea9eed1e

import Definitions.hex_b7.hex_24.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifAsm
import Definitions.hex_11.hex_9b.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifConj
import Definitions.hex_8e.hex_92.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifCoord
import Definitions.hex_3c.hex_a3.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnifVec
import Definitions.hex_58.hex_b0.Def_Development_WeilBound_CoreStatements_VolumeEquality_BaseUnif
import Theorems.hex_16.hex_bc.Thm_SheetDecomposition_baseUnifEx2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SheetDecomposition
namespace SheetDecomposition
theorem _root_.solution : BaseUnifEx := fun hG E _ _ _ H D l Xo c Y sm j j' n h₁ h₂ h₃ =>
  (baseUnifEx2 hG E H D l Xo c Y sm j j' n h₁ h₂ h₃).elim fun B _ => ⟨B⟩
end SheetDecomposition
