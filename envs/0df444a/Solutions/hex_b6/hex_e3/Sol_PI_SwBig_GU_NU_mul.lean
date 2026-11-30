-- Prove2me | solution 1 for PI.SwBig.GU.NU.mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:16.308737+00:00
-- url     : https://prove2.me/submissions/2d191360-e67f-4636-a595-c91ee626a210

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
namespace NU
theorem _root_.solution {A B : Mat k r} (hA : NU A) (hB : NU B) : NU (A * B) := by
  intro x y hxy
  rw [Matrix.mul_apply, Finset.sum_eq_single x]
  · rw [hA x x le_rfl, hB x y hxy, Matrix.one_apply_eq, one_mul]
  · intro z _ hzx
    by_cases hz : lv k r z ≤ lv k r x
    · rw [hA x z hz, Matrix.one_apply_ne (Ne.symm hzx), zero_mul]
    · have hzy : z ≠ y := by rintro rfl; omega
      rw [hB z y (by omega), Matrix.one_apply_ne hzy, mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end NU
end PI.SwBig.GU
