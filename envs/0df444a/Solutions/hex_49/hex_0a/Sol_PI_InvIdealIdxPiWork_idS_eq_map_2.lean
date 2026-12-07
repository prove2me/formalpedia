-- Prove2me | solution 2 for PI.InvIdealIdxPiWork.idS_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:39:11.675252+00:00
-- url     : https://prove2.me/submissions/43e29f58-9216-4610-966c-fac0cc72abac

import Mathlib
import Definitions.hex_ef.hex_2d.Def_Formalism_PeriodIntegrals_InvIdealIdxPi
import Definitions.hex_c4.hex_d3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_InvertibleIdealIndex_SubmodulePiToAddSubgroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.InvIdealIdxPiWork
open NumberField nonZeroDivisors
variable {E : Type} [Field E] [NumberField E]
theorem solution (I : Ideal (𝓞 E)) :
    idS I = I.toAddSubgroup.map (algebraMap (𝓞 E) E).toAddMonoidHom := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
