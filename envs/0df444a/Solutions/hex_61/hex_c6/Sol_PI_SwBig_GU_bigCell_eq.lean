-- Prove2me | solution 1 for PI.SwBig.GU.bigCell_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:21:47.910102+00:00
-- url     : https://prove2.me/submissions/0c5d6e3a-3c04-47e8-b2ee-4dbf0c05cf41

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Theorems.hex_2d.hex_f3.Thm_PI_SwBig_GU_sg_val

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
theorem _root_.solution (c : Fin r → ℂ) : bigCell k r c 1 = M k r (tv k r c) := by
  ext x z
  have := x.isLt; have := z.isLt
  unfold bigCell M tv
  simp only [esI, Fin.ext_iff, sg_val, Matrix.one_apply]
  split_ifs <;> first | rfl | (exfalso; omega)
end PI.SwBig.GU
