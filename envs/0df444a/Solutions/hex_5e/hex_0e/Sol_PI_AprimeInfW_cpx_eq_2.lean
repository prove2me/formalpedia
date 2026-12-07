-- Prove2me | solution 2 for PI.AprimeInfW.cpx_eq
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T13:32:10.017984+00:00
-- url     : https://prove2.me/submissions/a9e0756d-cf46-4d6f-9387-42a1878275ee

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
theorem solution {k m : ℕ} (u : EuclideanSpace ℝ (Fin k × Fin m × Bool)) :
    Matrix.of (cpx u) = Matrix.of ((reimE (r := k) (m := m)).symm u) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
