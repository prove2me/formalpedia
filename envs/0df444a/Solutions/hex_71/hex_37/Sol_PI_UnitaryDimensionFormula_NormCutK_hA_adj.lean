-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.NormCutK.hA_adj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T15:41:51.575523+00:00
-- url     : https://prove2.me/submissions/bd1458b9-0590-4f07-881f-2d1bea9644ed

import Mathlib
import Definitions.hex_46.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_ReferenceReprMemLattice
import Definitions.hex_8a.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DualBetaReferenceCongruence
import Definitions.hex_69.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_MemMLOfInAt
import Theorems.hex_fa.hex_5a.Thm_PI_UnitaryDimensionFormula_NormCutK_hA_unit
import Theorems.hex_ca.hex_2e.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_fmat_inv_mul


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
variable {D : D7} (X : Formalism.L2.SG.HidaSetting.HidaSetting D)
namespace PI.UnitaryDimensionFormula.NormCutK
theorem _root_.solution (g : X.B.I.Gf) (x y : VA X.B.I) :
    hA X.B.I x (X.B.I.fmat g *ᵥ y) = hA X.B.I (X.B.I.fmat g⁻¹ *ᵥ x) y := by
  conv_lhs => rw [← hA_unit X g⁻¹ x (X.B.I.fmat g *ᵥ y)]
  rw [Matrix.mulVec_mulVec, fmat_inv_mul, Matrix.one_mulVec]
end PI.UnitaryDimensionFormula.NormCutK
