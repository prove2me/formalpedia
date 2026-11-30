-- Prove2me | solution 1 for PI.SwBig.GU.Supp.conjT
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T17:46:27.581164+00:00
-- url     : https://prove2.me/submissions/e9040244-3cfe-4ac2-8d6a-f31166de8a28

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
theorem _root_.solution {A : Mat k r} {R : ℕ → ℕ → Prop} (h : Supp A R) : Supp Aᴴ (fun a b => R b a) := by
  intro x y hxy
  exact h y x (fun h0 => hxy (by rw [conjTranspose_apply, h0, star_zero]))
end Supp
end PI.SwBig.GU
