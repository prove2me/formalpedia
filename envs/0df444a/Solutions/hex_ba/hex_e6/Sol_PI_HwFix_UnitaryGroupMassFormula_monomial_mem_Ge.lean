-- Prove2me | solution 1 for PI.HwFix.UnitaryGroupMassFormula.monomial_mem_Ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:18:42.121394+00:00
-- url     : https://prove2.me/submissions/6cd47bec-c211-4f37-a40b-dd36556dbbc4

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
theorem _root_.solution (w : σ → ℕ) (m : σ →₀ ℕ) (c : K) : monomial m c ∈ Ge w (Finsupp.weight w m) := by
  classical
  rw [mem_Ge]
  intro m' hm'
  rw [coeff_monomial, if_neg]
  rintro rfl
  exact lt_irrefl _ hm'
end PI.HwFix.UnitaryGroupMassFormula
