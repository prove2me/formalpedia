-- Prove2me | solution 1 for PI.FlagFrameDeterminants.frameExp_succ
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:16:31.826703+00:00
-- url     : https://prove2.me/submissions/097bf0de-98bf-4f72-a22a-1d22187b11f9

import Mathlib
import Definitions.hex_b8.hex_97.Def_Formalism_PeriodIntegrals_TripleFrameDeterminant
import Definitions.hex_7d.hex_5f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IsometryDeterminant_LocalDet
import Definitions.hex_48.hex_89.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FrameDeterminant_FrameA

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField
open PI PI.FlagFrameDeterminants
open Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : Formalism.BasicNotions.HSpace E} {r : ℕ} {T T' : E}
namespace PI.FlagFrameDeterminants
theorem _root_.solution (r j : ℕ) : frameExp r (j + 1) = frameExp r j + (r - j) := by
  unfold frameExp
  rw [Finset.sum_Icc_succ_top (by omega)]
  omega
end PI.FlagFrameDeterminants
