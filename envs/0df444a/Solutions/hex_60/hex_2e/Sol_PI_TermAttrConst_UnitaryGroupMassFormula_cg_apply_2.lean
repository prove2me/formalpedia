-- Prove2me | solution 2 for PI.TermAttrConst.UnitaryGroupMassFormula.cg_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:38:29.82829+00:00
-- url     : https://prove2.me/submissions/e47a40d4-b4d6-4295-94fe-4636d743112f

import Mathlib
import Definitions.hex_09.hex_80.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_LeadMinorEMulUpper
import Definitions.hex_65.hex_05.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_TermAttractorConstant_SpanFrameLtSucc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open PI PI.TermAttrConst PI.TermAttrConst.UnitaryGroupMassFormula
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.TermDef PI.DCRelEquiv PI.DCRelEquiv.UnitaryGroupMassFormula
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T T' : E}
theorem solution (g : S.V ≃ₗ[E] S.V) (Y : S.V →ₗ[E] S.V) (v : S.V) : cg g Y v = g (Y (g.symm v)) := by 
  rfl
