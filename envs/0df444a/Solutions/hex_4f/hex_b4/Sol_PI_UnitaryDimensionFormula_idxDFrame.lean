-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.idxDFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T06:08:19.207462+00:00
-- url     : https://prove2.me/submissions/0bbe4de9-099f-458b-acea-cf7cdfd7c126

import Mathlib
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Definitions.hex_3f.hex_55.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAFrG
import Definitions.hex_fe.hex_17.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxAJacE
import Definitions.hex_3d.hex_4e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDSI
import Definitions.hex_30.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrameAsm
import Theorems.hex_86.hex_29.Thm_PI_UnitaryDimensionFormula_idxDFrame_of
import Theorems.hex_0a.hex_d9.Thm_PI_UnitaryDimensionFormula_frGram
import Theorems.hex_84.hex_6a.Thm_PI_UnitaryDimensionFormula_idxDJacE
import Theorems.hex_c9.hex_a7.Thm_PI_UnitaryDimensionFormula_idxDSig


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
  PI.UnitaryDimensionFormula.unitaryCongruence PI.UnitaryDimensionFormula.NormCutK PI.UnitaryDimensionFormula.FrameX
open PI PI.UnitaryDimensionFormula
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace PI.UnitaryDimensionFormula
theorem _root_.solution : IdxDFrame := idxDFrame_of idxDSig idxDJacE frGram
end PI.UnitaryDimensionFormula
