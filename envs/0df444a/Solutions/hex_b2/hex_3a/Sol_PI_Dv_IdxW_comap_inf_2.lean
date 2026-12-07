-- Prove2me | solution 2 for PI.Dv.IdxW.comap_inf
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:30:32.977553+00:00
-- url     : https://prove2.me/submissions/4bdce776-c504-4b72-9b15-a88e5ce154ea

import Mathlib
import Definitions.hex_95.hex_dd.Def_Formalism_PeriodIntegrals_IdxCalc
import Definitions.hex_15.hex_f9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_ElementDenominator
import Definitions.hex_f1.hex_6a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_IndexCalculation_IsLocalizedModuleToSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.Dv PI.Dv.IdxW
open Module
variable {R : Type*} [CommRing R] (S : Submonoid R)
variable {V : Type*} [AddCommGroup V] [Module R V]
theorem solution (M N : Submodule R V) : N.comap M.subtype = (M ⊓ N).comap M.subtype := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
