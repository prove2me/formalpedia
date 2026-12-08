-- Prove2me | solution 2 for PI.UnitaryGroupMassFormula.ScalDeg.polD_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T03:58:03.961546+00:00
-- url     : https://prove2.me/submissions/545d5ddf-588a-4948-8a72-50efdc5a1e26

import Mathlib
import Definitions.hex_b7.hex_fe.Def_Formalism_PeriodIntegrals_ScalDeg
import Definitions.hex_23.hex_34.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ScalarDegree_ScalDegMain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.ScalDeg
open MvPolynomial PI.ScalDeg
theorem solution {T : Type} {N N' : ℕ} (s : T → ℂ) (Q : MvPolynomial (FrV T N) ℂ)
    (y' : T → Matrix (Fin N') (Fin N') ℂ) : polD s Q y' = aeval (gv s y') Q := by 
  first | rfl | exact Iff.rfl | (ext; rfl)
