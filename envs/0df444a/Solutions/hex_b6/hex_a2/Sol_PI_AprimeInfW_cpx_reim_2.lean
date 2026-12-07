-- Prove2me | solution 2 for PI.AprimeInfW.cpx_reim
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:34:36.688089+00:00
-- url     : https://prove2.me/submissions/225e5f81-938d-432d-bbb2-4c3a0033803f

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
theorem solution {k m : ℕ} (Y : Matrix (Fin k) (Fin m) ℂ) (a b) : cpx (reim Y) a b = Y a b := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
