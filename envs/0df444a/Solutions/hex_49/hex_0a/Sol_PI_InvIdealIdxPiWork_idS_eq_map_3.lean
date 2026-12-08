-- Prove2me | solution 3 for PI.InvIdealIdxPiWork.idS_eq_map
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:34:27.225318+00:00
-- url     : https://prove2.me/submissions/f9522042-f095-4f9e-8c0e-cacf02b2fc5b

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
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold idS; try unfold I.toAddSubgroup.map; try unfold algebraMap; first | rfl | ring | abel | norm_num | simp_all | grind)
