-- Prove2me | solution 2 for PI.KerIso.FourSqW.conjK_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T08:35:06.297724+00:00
-- url     : https://prove2.me/submissions/3eb1ed75-502c-4fdd-b1c7-e6616f711deb

import Mathlib
import Definitions.hex_bd.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FourSquareQuaternions_FourSqOf
import Definitions.hex_60.hex_10.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_FourSquareQuaternions_OrthogonalDiagonal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open Module
open PI PI.KerIso PI.KerIso.FourSqW
variable {K E : Type} [Field K] [NumberField K] [Field E] [NumberField E] [Algebra K E]
theorem solution (cj : E ≃ₐ[ℚ] E) (hc : IsConj K cj) (k : K) : conjK cj hc k = conjFun cj hc k := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl) | simp | simp_all
