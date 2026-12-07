-- Prove2me | solution 2 for PI.HookSteps.Cap.mulLeft_eq_lmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T16:15:58.766636+00:00
-- url     : https://prove2.me/submissions/ddc28661-f8a0-438a-8b3d-edd27b0f20bd

import Definitions.hex_4b.hex_f1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliMain
import Definitions.hex_c0.hex_ce.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_HookLengthBound_CapelliOps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.HookSteps PI.HookSteps.Cap
open MvPolynomial Finset
theorem solution (N : ℕ) (p : MvPolynomial (Fin N × Fin N) ℚ) :
    LinearMap.mulLeft ℚ p = Algebra.lmul ℚ (MvPolynomial (Fin N × Fin N) ℚ) p := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
