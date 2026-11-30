-- Prove2me | solution 1 for PI.SwBig.GU.mul_M_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T05:27:22.763072+00:00
-- url     : https://prove2.me/submissions/73aa9a20-178a-445b-90fb-cf21b598854f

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
theorem _root_.solution (A : Mat k r) (g : Fin (2 * r + k + 1) → ℂ) (x y : Fin (2 * r + k + 1)) :
    (A * M k r g) x y = A x (sg k r y) * g y := by
  rw [Matrix.mul_apply, Finset.sum_eq_single (sg k r y)]
  · simp [M]
  · intro z _ hz; simp [M, hz]
  · intro h; exact absurd (Finset.mem_univ _) h
end PI.SwBig.GU
