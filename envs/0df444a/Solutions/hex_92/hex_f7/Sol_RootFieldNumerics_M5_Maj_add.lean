-- Prove2me | solution 1 for RootFieldNumerics.M5.Maj.add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T08:59:23.710101+00:00
-- url     : https://prove2.me/submissions/e059eacb-2d5f-4d1e-98e3-d6b41f69a1b4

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
theorem _root_.solution {f g : Polynomial ℝ} {c d A : ℝ} (hf : Maj f c A) (hg : Maj g d A) : Maj (f + g) (c + d) A := by
  intro s
  rw [coeff_add, add_mul, add_div]
  exact (abs_add_le _ _).trans (add_le_add (hf s) (hg s))
end Maj
end RootFieldNumerics.M5
