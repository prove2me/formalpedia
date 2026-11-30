-- Prove2me | solution 1 for PI.SwBig.GU.NU_supp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:24.266403+00:00
-- url     : https://prove2.me/submissions/0348cdb9-424a-47ab-a674-880b0c650786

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
theorem _root_.solution {A : Mat k r} (h : NU A) : Supp A (fun a b => a ≤ b) := by
  intro x y hxy
  by_contra hc
  apply hxy
  rw [h x y (by omega), Matrix.one_apply_ne]
  rintro rfl; omega
end PI.SwBig.GU
