-- Prove2me | solution 1 for PI.FRS.Xa_eq_of_same
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T18:26:22.612174+00:00
-- url     : https://prove2.me/submissions/da4cb931-a0e9-4900-ac64-ca420d636df3

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_8b.hex_e8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CNeZeroOfSame
import Theorems.hex_92.hex_b5.Thm_PI_FRS_Xa_le_of_same
import Theorems.hex_9c.hex_65.Thm_PI_FRS_le_Xa_of_same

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
theorem _root_.solution (F : FlagG S r T) (F' : FlagG S r T') (c : Fin (r + 1) → E)
    (hs : SameFlag F F' c) (a : ℕ) (ha : a ≤ r) : F'.Xa a = F.Xa a := le_antisymm (Xa_le_of_same F F' c hs a) ((le_Xa_of_same F F' c hs a ha).1)
end PI.FRS
