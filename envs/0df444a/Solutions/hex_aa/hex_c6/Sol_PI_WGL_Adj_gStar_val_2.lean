-- Prove2me | solution 2 for PI.WGL.Adj.gStar_val
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T05:51:25.022482+00:00
-- url     : https://prove2.me/submissions/8a24338a-a823-4548-a64f-374ffe517673

import Mathlib
import Definitions.hex_cb.hex_22.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_AdjBase
import Definitions.hex_04.hex_eb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GelfandTsetlinLowering_SqActMemNabla
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.WGL PI.WGL.Adj
open Formalism.BasicNotions MvPolynomial
theorem solution {N : ℕ} (g : GL (Fin N) ℂ) :
    ((gStar g : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ) = Matrix.conjTranspose (g : Matrix (Fin N) (Fin N) ℂ) := by 
  rfl
