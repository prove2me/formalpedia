-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.jaR_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:37:55.067494+00:00
-- url     : https://prove2.me/submissions/9c537187-fcb3-4733-98f5-1000f6d756fa

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_fe.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAJacE

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open NumberField Formalism.MainNotions.S Polynomial
open PI PI.UnitaryDimensionFormula
variable (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PI.UnitaryDimensionFormula
theorem _root_.solution (a : Af F) : jaR F E a = (1 : E) ⊗ₜ[F] a := by
  rfl
end PI.UnitaryDimensionFormula
