-- Prove2me | solution 1 for PI.NRL.herm_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:06:02.471256+00:00
-- url     : https://prove2.me/submissions/89080e5d-ed5f-4dee-a9fc-459c17066577

import Mathlib
import Definitions.hex_85.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsPrimitiveSub
import Definitions.hex_13.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_TvMapApply
import Definitions.hex_04.hex_19.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ExistsMulEqOneAddSmulOfRowsGe
import Definitions.hex_f0.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_NormRepresentationLift_ActsByFrameAct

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
open PI PI.NRL
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E}
namespace PI.NRL
theorem _root_.solution (x y : S.V) : S.hT y x = star (S.hT x y) := by
  first
    | exact (S.herm x y).symm
    | exact (S.herm.eq x y).symm
    | (rw [← S.herm x y]; rfl)
    | (rw [← S.herm.eq x y]; rfl)
end PI.NRL
