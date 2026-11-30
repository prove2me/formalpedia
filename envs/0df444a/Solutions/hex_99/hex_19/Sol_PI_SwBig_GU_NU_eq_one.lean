-- Prove2me | solution 1 for PI.SwBig.GU.NU_eq_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:17.871144+00:00
-- url     : https://prove2.me/submissions/b9274f8b-b001-4e9d-b497-017cf59a6233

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
theorem _root_.solution {A : Mat k r} (h : NU A) (hs : Supp A (fun a b => b ≤ a)) : A = 1 := by
  ext x y
  by_cases hxy : lv k r y ≤ lv k r x
  · exact h x y hxy
  · have hne : x ≠ y := by rintro rfl; exact hxy le_rfl
    rw [Matrix.one_apply_ne hne]
    by_contra h0
    exact hxy (hs x y h0)
end PI.SwBig.GU
