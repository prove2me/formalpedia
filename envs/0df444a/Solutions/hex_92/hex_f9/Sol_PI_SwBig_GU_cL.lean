-- Prove2me | solution 1 for PI.SwBig.GU.cL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:32.209502+00:00
-- url     : https://prove2.me/submissions/cd610be1-232e-42bc-b03e-5ea165df4943

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply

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
theorem _root_.solution {A B X : Mat k r} (h : A * B = 1) : A * (B * X) = X := by
  rw [← Matrix.mul_assoc, h, Matrix.one_mul]
end PI.SwBig.GU
