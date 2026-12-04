-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.sig_eps
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T15:37:44.859101+00:00
-- url     : https://prove2.me/submissions/722b10ee-4571-4003-aede-c5f22abd7647

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_9d.hex_c7.Thm_PI_UnitaryDimensionFormula_FrameX_idempotent_conj_fixed
import Theorems.hex_0c.hex_0a.Thm_PI_UnitaryDimensionFormula_FrameX_eps_eq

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
open PI.UnitaryDimensionFormula
variable {D : D7} {X : HidaSetting D}
variable {e : Af X.B.I.F}
namespace PI.UnitaryDimensionFormula.FrameX
theorem _root_.solution : sigA X.B.I (epsX X e) = E1 X e * sigA X.B.I X.ew := by
  rw [eps_eq, map_mul, idempotent_conj_fixed]
end PI.UnitaryDimensionFormula.FrameX
