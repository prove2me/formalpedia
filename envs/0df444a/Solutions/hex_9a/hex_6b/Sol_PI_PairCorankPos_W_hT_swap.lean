-- Prove2me | solution 1 for PI.PairCorankPos.W.hT_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T04:41:38.194358+00:00
-- url     : https://prove2.me/submissions/0135f6a8-42c0-46ba-ac5e-d1b6dcff4c42

import Mathlib
import Definitions.hex_b6.hex_c6.Def_Formalism_PeriodIntegrals_PairCorankPos
import Definitions.hex_c2.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_PairCorankPositivity_EqZeroOfMulVec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.PairCorankPos PI.PairCorankPos.W
open NumberField Module Formalism.BasicNotions Formalism.MainNotions.S
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] [StarRing E]
namespace PI.PairCorankPos.W
theorem _root_.solution (S : HSpace E) (x y : S.V) : S.hT y x = star (S.hT x y) := by
  rw [← S.herm.eq x y, starRingEnd_apply]
end PI.PairCorankPos.W
