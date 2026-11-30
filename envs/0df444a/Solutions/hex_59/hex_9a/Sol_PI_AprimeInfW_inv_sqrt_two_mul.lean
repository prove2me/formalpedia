-- Prove2me | solution 1 for PI.AprimeInfW.inv_sqrt_two_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:13:00.579965+00:00
-- url     : https://prove2.me/submissions/ff9eb613-ccef-464d-9878-ca802d0bd498

import Mathlib
import Definitions.hex_66.hex_36.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_PjCong
import Definitions.hex_79.hex_f2.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_ArchimedeanOrbitMeasures_NormInvSqrtTwoSq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.AprimeInfW
open MeasureTheory Matrix
namespace PI.AprimeInfW
theorem _root_.solution : r2 * (Real.sqrt 2 : ℂ) = 1 := by
  rw [r2, ← Complex.ofReal_mul, inv_mul_cancel₀ (Real.sqrt_ne_zero'.mpr two_pos), Complex.ofReal_one]
end PI.AprimeInfW
