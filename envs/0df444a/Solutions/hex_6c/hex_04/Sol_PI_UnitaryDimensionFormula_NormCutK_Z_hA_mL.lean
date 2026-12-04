-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.NormCutK.Z_hA_mL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T16:11:47.729162+00:00
-- url     : https://prove2.me/submissions/dce22a74-cc88-4aeb-b84a-dd35d6e6a6d4

import Mathlib
import Definitions.hex_69.hex_7c.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_MemMLOfInAt
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Theorems.hex_08.hex_63.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_Z_sig
import Theorems.hex_58.hex_c1.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_symm
import Theorems.hex_6f.hex_b8.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_mL_Qs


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
theorem _root_.solution {d w : VA X.B.I} (hd : d ∈ mL X.B.I X.B.g) (hw : w ∈ X.B.I.Lf) :
    ZMod' X.B.I X.B.g (hA X.B.I d w) := by
  rw [hA_symm]
  exact Z_sig X.B.I X.B.g (mL_Qs X.B.I X.B.g hw hd)
end PI.UnitaryDimensionFormula.NormCutK
