-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.NormCutK.isUnit_det_leviM
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:09:03.724436+00:00
-- url     : https://prove2.me/submissions/d5c34980-7307-4446-a397-3cf934cbf480

import Mathlib
import Definitions.hex_69.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_MemMLOfInAt
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Theorems.hex_f8.hex_2d.Thm_PI_UnitaryDimensionFormula_NormCutK_leviM_mul_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ComplexConjugate TensorProduct
open MeasureTheory NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Matrix Formalism.L2.SG.TermOp Formalism.L2.SG.HidaSetting
  PI.UnitaryDimensionFormula.unitaryCongruence
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.NormCutK
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : Formalism.L2.SG.HidaSetting.HidaSetting D} (TR : TypedRed X)
namespace PI.UnitaryDimensionFormula.NormCutK
theorem _root_.solution {x : X.B.I.Gf} (hx : Good X x) (v : TR.Pl) : IsUnit (leviM TR x v).det :=
  isUnit_iff_exists_inv.2 ⟨(leviM TR x⁻¹ v).det, by rw [← Matrix.det_mul, leviM_mul_inv TR hx, Matrix.det_one]⟩
end PI.UnitaryDimensionFormula.NormCutK
