-- Prove2me | solution 1 for RootFieldNumerics.M5.Maj.one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T09:05:13.563132+00:00
-- url     : https://prove2.me/submissions/945b6540-9914-42b6-8a58-baa8c3919f30

import Definitions.hex_66.hex_2b.Def_Development_WeilBound_CoreStatements_FlagImmersions_AltCMul
import Definitions.hex_f6.hex_38.Def_Development_WeilBound_CoreStatements_FlagImmersions_RrCoeffSucc

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open RootFieldNumerics RootFieldNumerics.M5
namespace RootFieldNumerics.M5
namespace Maj
theorem _root_.solution : Maj 1 1 0 := by
  intro s
  rcases s with _ | s
  · simp
  · simp [coeff_one]
end Maj
end RootFieldNumerics.M5
