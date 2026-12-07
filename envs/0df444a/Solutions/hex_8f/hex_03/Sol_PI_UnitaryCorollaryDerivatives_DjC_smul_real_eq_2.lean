-- Prove2me | solution 2 for PI.UnitaryCorollaryDerivatives.DjC.smul_real_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:25:18.284457+00:00
-- url     : https://prove2.me/submissions/65944428-2195-4bdf-a82d-6cdffab8a928

import Definitions.hex_8c.hex_23.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveA
import Definitions.hex_df.hex_32.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_UnipotentCorrectionU1_DjCurveB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
noncomputable section
open PI PI.UnitaryCorollaryDerivatives PI.UnitaryCorollaryDerivatives.DjC
open Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.U
variable {N j : ℕ}
theorem solution (Y : Matrix (Fin N) (Fin N) ℂ) (t : ℝ) : (t : ℂ) • Y = t • Y := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
