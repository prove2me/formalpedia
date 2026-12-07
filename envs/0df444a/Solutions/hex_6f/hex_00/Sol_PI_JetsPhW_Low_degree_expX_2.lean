-- Prove2me | solution 2 for PI.JetsPhW.Low.degree_expX
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:25:40.010617+00:00
-- url     : https://prove2.me/submissions/2c64e5b8-c6db-405e-a3d3-143e47f73387

import Mathlib
import Definitions.hex_55.hex_68.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_JetIntegrality_CoeffSubstOfDegreeEqOne
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.JetsPhW PI.JetsPhW.Low
variable {K : Type*} [CommRing K]
theorem solution : Finsupp.degree E0 = 1 := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
