-- Prove2me | solution 1 for PI.AprimeInfW.cpx_reim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T11:25:04.221459+00:00
-- url     : https://prove2.me/submissions/5d1cafb3-c99b-428f-806f-b7294f8e8f5e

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
theorem _root_.solution {k m : ℕ} (Y : Matrix (Fin k) (Fin m) ℂ) (a b) : cpx (reim Y) a b = Y a b := by
  apply Complex.ext <;> simp [cpx, reim]
end PI.AprimeInfW
