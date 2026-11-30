-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.Ge_mono
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:25:07.424938+00:00
-- url     : https://prove2.me/submissions/2a11394b-1e85-4b5b-a591-15e08ed222a5

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
import Theorems.hex_48.hex_14.Thm_PI_HwFix_UnitaryGroupMassFormula_mem_Ge

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open PI PI.HwFix PI.HwFix.UnitaryGroupMassFormula
variable {σ : Type*} {K : Type*} [Field K]
namespace PI.HwFix.UnitaryGroupMassFormula
theorem _root_.solution {w : σ → ℕ} {d e : ℕ} (h : d ≤ e) {F : MvPolynomial σ K} (hF : F ∈ Ge w e) : F ∈ Ge w d :=
  mem_Ge.2 fun m hm => mem_Ge.1 hF m (lt_of_lt_of_le hm h)
end PI.HwFix.UnitaryGroupMassFormula
