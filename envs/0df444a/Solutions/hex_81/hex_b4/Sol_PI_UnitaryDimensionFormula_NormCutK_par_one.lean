-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.NormCutK.par_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T15:38:10.843155+00:00
-- url     : https://prove2.me/submissions/58d7addb-f24e-4447-a4f2-fa216ddba2ed

import Mathlib
import Definitions.hex_46.hex_88.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_ReferenceReprMemLattice
import Definitions.hex_8a.hex_7b.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_DualBetaReferenceCongruence
import Definitions.hex_69.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_MemMLOfInAt
import Theorems.hex_1a.hex_44.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_K_one
import Theorems.hex_d7.hex_a3.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_sub_Mo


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
theorem _root_.solution : Par X 1 := by
  refine ⟨K_one X.B.I, fun a => ?_, fun j => ?_⟩
  · rw [show X.B.I.fmat 1 = 1 from rfl, Matrix.one_mulVec]; exact sub_Mo X.B.I ⟨a, rfl⟩
  · rw [show X.B.I.fmat 1 = 1 from rfl, Matrix.one_mulVec]; exact sub_Mo X.B.I (Or.inr ⟨j, rfl⟩)
end PI.UnitaryDimensionFormula.NormCutK
