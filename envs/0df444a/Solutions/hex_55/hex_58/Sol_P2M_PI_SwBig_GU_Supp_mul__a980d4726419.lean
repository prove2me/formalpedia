-- Prove2me | solution 1 for P2M_PI_SwBig_GU_Supp_mul__a980d4726419
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T17:45:23.219538+00:00
-- url     : https://prove2.me/submissions/7afe680d-d8e2-4151-b431-34e35ad35a79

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
namespace Supp
theorem _root_.solution {A B : Mat k r} {R S T : ℕ → ℕ → Prop} (hA : Supp A R) (hB : Supp B S)
    (hT : ∀ a b c, R a b → S b c → T a c) : Supp (A * B) T := by
  intro x y h
  rw [Matrix.mul_apply] at h
  obtain ⟨z, _, hz⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  exact hT _ _ _ (hA x z (left_ne_zero_of_mul hz)) (hB z y (right_ne_zero_of_mul hz))
end Supp
end PI.SwBig.GU
