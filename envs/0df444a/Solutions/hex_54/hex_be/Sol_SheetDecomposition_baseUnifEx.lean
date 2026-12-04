-- Prove2me | solution 1 for SheetDecomposition.baseUnifEx
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-04T09:04:02.678132+00:00
-- url     : https://prove2.me/submissions/a2db9fbd-d346-481a-9f1f-1960fb1bcb72

import Mathlib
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

theorem solution : BaseUnifEx := fun hG E _ _ _ H D l Xo c Y sm j j' n h₁ h₂ h₃ =>
  (baseUnifEx2 hG E H D l Xo c Y sm j j' n h₁ h₂ h₃).elim fun B _ => ⟨B⟩
