-- Prove2me | solution 1 for P2M_PI_FRS_coefX_e__7246126accd0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T22:22:23.873002+00:00
-- url     : https://prove2.me/submissions/4d19a031-0db8-4149-81fb-3761d5dbc654

import Mathlib
import Definitions.hex_9c.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_DualExists
import Definitions.hex_38.hex_91.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FlagScalarRelevance_CoefXOfMem
import Theorems.hex_41.hex_dd.Thm_PI_FRS_coefX_of_mem
import Theorems.hex_49.hex_1f.Thm_PI_FRS_e_mem_X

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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace PI.FRS
theorem _root_.solution (F : FlagG S r T) (j k : Fin r) :
    F.coefX (F.e j) k = if j = k then 1 else 0 := by
  rw [coefX_of_mem F _ (e_mem_X F j), F.e_indep.repr_eq_single j _ rfl, Finsupp.single_apply]
end PI.FRS
