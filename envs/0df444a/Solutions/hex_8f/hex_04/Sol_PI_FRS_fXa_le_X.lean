-- Prove2me | solution 1 for PI.FRS.fXa_le_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T19:22:05.989045+00:00
-- url     : https://prove2.me/submissions/91c6c4ef-3e71-4e0c-9d69-e9af8266d42c

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.FRS
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.IdCell
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
namespace PI.FRS
theorem _root_.solution (F : FlagG S r T) (a : ℕ) : F.Xa a ≤ F.X := Submodule.span_mono (Set.image_subset_range _ _)
end PI.FRS
