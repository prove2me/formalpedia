-- Prove2me | solution 1 for PI.GTNum.sg_le_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-25T09:41:02.608069+00:00
-- url     : https://prove2.me/submissions/fe590435-3f66-4c07-8cf5-9ede07ffecb3

import Mathlib
import Definitions.hex_ca.hex_b8.Def_Formalism_PeriodIntegrals_GTDefs
import Definitions.hex_1e.hex_63.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinTopCoefficient_CardEraseIccMin
import Definitions.hex_8a.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinTopCoefficient_InterlacingDefectEqCard
import Definitions.hex_db.hex_b8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinTopCoefficient_NumMore

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.GTNum
open Formalism.BasicNotions PI Finset
variable {n N : ℕ} (h : n + 1 = N) (lam : DomWeight N) (sg : DomWeight n)
namespace PI.GTNum
theorem _root_.solution (hI : Interlace h lam sg) (j : Fin n) : sg.w j ≤ lam.w ⟨0, by omega⟩ :=
  le_trans (hI j).1 (lam.anti (Fin.mk_le_mk.2 (Nat.zero_le _)))
end PI.GTNum
