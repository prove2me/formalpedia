-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.rel_ez
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:39:07.204697+00:00
-- url     : https://prove2.me/submissions/7bade4df-2b82-4a12-af76-f23ad861af28

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_4c.hex_98.Thm_PI_UnitaryDimensionFormula_FrameX_hA_crd
import Theorems.hex_0b.hex_94.Thm_PI_UnitaryDimensionFormula_FrameX_ev_fix
import Theorems.hex_11.hex_ed.Thm_Formalism_L2_SG_PoincareInHH_Cut_hA_crd
import Theorems.hex_fa.hex_5a.Thm_PI_UnitaryDimensionFormula_NormCutK_hA_unit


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
variable (X)
namespace PI.UnitaryDimensionFormula.FrameX
theorem _root_.solution (u : D.what₂.Word) (a : Fin D.R.rS) : hA X.B.I (incl X.B.I (X.eR a)) (zv X u) = 0 := by
  rw [← ev_fix X u a, zv, hA_unit]
  show hA X.B.I (incl X.B.I (X.crd (X.eX a))) (incl X.B.I (X.crd (X.zu u))) = 0
  rw [hA_crd, (X.zu_orth u a).1, map_zero, map_zero]
end PI.UnitaryDimensionFormula.FrameX
