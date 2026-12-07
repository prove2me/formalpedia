-- Prove2me | solution 2 for PI.HwFix.UnitaryGroupMassFormula.mem_Ge
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:46:57.875165+00:00
-- url     : https://prove2.me/submissions/b337f5ca-76b8-4680-bf96-962238b77856

import Mathlib
import Definitions.hex_96.hex_cc.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HighestWeightFixedVectors_MonomialMemGe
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
theorem solution {w : σ → ℕ} {d : ℕ} {F : MvPolynomial σ K} :
    F ∈ Ge w d ↔ ∀ m, Finsupp.weight w m < d → coeff m F = 0 := by 
  exact Iff.rfl
