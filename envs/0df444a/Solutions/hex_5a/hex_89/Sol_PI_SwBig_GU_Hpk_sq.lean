-- Prove2me | solution 1 for PI.SwBig.GU.Hpk_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:21:44.789758+00:00
-- url     : https://prove2.me/submissions/43cf753a-a55a-441c-abaa-cdd2545e6053

import Mathlib
import Definitions.hex_fc.hex_3c.Def_Formalism_PeriodIntegrals_LongWeylElementSquare
import Definitions.hex_cd.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GaussianUniqueness_MulMApply
import Theorems.hex_8a.hex_98.Thm_PI_SwBig_GU_sn_sg
import Theorems.hex_13.hex_4d.Thm_PI_SwBig_GU_sn_mul_self
import Theorems.hex_26.hex_2a.Thm_PI_SwBig_GU_M_mul
import Theorems.hex_cc.hex_31.Thm_PI_SwBig_GU_Hpk_eq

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
theorem _root_.solution : Hpk k r * Hpk k r = 1 := by
  rw [Hpk_eq, M_mul, ← diagonal_one]; congr 1; funext y; rw [sn_sg, sn_mul_self]
end PI.SwBig.GU
