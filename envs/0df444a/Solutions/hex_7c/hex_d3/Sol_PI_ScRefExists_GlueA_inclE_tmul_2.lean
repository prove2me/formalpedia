-- Prove2me | solution 2 for PI.ScRefExists.GlueA.inclE_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:38:42.29997+00:00
-- url     : https://prove2.me/submissions/0b8e278d-1d68-47a9-abe4-3adee5fc5d17

import Mathlib
import Definitions.hex_08.hex_b7.Def_Formalism_PeriodIntegrals_ScRefExists
import Definitions.hex_cb.hex_7a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeReferenceFrame_HANegRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.MainNotions.S
open scoped TensorProduct
open PI PI.ScRefExists PI.ScRefExists.GlueA
variable (I : Formalism.MainNotions.S.AutInst)
theorem solution (a : I.E) : Formalism.UG.inclE (F := I.F) (Af I.F) a = a ⊗ₜ[I.F] (1 : Af I.F) := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
