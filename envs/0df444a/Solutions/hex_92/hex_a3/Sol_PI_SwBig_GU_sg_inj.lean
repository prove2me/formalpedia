-- Prove2me | solution 1 for PI.SwBig.GU.sg_inj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:27:15.998326+00:00
-- url     : https://prove2.me/submissions/f81ce33a-872f-4392-8878-0ad08444bbbc

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Theorems.hex_9c.hex_dd.Thm_PI_SwBig_GU_sg_sg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PI PI.SwBig PI.SwBig.GU
variable {k r : ℕ}
namespace PI.SwBig.GU
theorem _root_.solution {i j : Fin (2 * r + k + 1)} (h : sg k r i = sg k r j) : i = j := by
  rw [← sg_sg i, h, sg_sg]
end PI.SwBig.GU
