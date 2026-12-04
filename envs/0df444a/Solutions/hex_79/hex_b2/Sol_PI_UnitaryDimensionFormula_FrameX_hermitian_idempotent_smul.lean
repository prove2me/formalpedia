-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.hermitian_idempotent_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T15:37:55.002257+00:00
-- url     : https://prove2.me/submissions/52fbe70a-2fc1-4aee-a466-65bbd2111647

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_48.hex_de.Thm_PI_UnitaryDimensionFormula_FrameX_idempotent_mul_self
import Theorems.hex_9d.hex_c7.Thm_PI_UnitaryDimensionFormula_FrameX_idempotent_conj_fixed
import Theorems.hex_5e.hex_ee.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_smul_left


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical TensorProduct
open Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.TermOp
  PI.UnitaryDimensionFormula.unitaryCongruence PI.UnitaryDimensionFormula.NormCutK
open PI PI.UnitaryDimensionFormula PI.UnitaryDimensionFormula.FrameX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (X : HidaSetting D)
variable {X}
namespace PI.UnitaryDimensionFormula.FrameX
theorem _root_.solution {e : Af X.B.I.F} (he : e * e = e) (x y : VA X.B.I) :
    hA X.B.I (E1 X e • x) (E1 X e • y) = E1 X e * hA X.B.I x y := by
  rw [hA_smul_left, hA_smul_right, idempotent_conj_fixed, ← mul_assoc, idempotent_mul_self X he]
end PI.UnitaryDimensionFormula.FrameX
