-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.N_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T17:41:37.240692+00:00
-- url     : https://prove2.me/submissions/31446d87-bf3c-4f4e-9e8f-858208d730a2

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_2e.hex_3f.Thm_PI_UnitaryDimensionFormula_FrameX_integral_circleChar
import Theorems.hex_80.hex_91.Thm_PI_UnitaryDimensionFormula_FrameX_smul_int_mem
import Theorems.hex_79.hex_b2.Thm_PI_UnitaryDimensionFormula_FrameX_hermitian_idempotent_smul
import Theorems.hex_4d.hex_a8.Thm_PI_UnitaryDimensionFormula_FrameX_zh_cong
import Theorems.hex_cb.hex_26.Thm_PI_UnitaryDimensionFormula_FrameX_zh_Lf
import Theorems.hex_2a.hex_a4.Thm_PI_UnitaryDimensionFormula_FrameX_Z_pair
import Theorems.hex_bd.hex_28.Thm_PI_UnitaryDimensionFormula_NormCutK_frame_Lf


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
variable (hJ : IdxDJacE) {e : Af X.B.I.F} (hE : EgProp X.B.I.F X.B.g e) (u : D.what₂.Word)
include hJ hE
namespace PI.UnitaryDimensionFormula.FrameX
theorem _root_.solution : ZMod' X.B.I X.B.g (hA X.B.I (zh X e u) (zh X e u) + E1 X e) := by
  have hz0 := (frame_Lf X).2.2.1
  have hc := zh_cong hJ hE u
  have h1 := Z_pair hc hc (zh_Lf hJ hE u) (smul_int_mem (integral_circleChar X hE.1) hz0)
  rw [hermitian_idempotent_smul hE.2.1] at h1
  have h2 := Z_smul X.B.I X.B.g (integral_circleChar X hE.1) X.formsAtZero.1
  have := Z_add X.B.I X.B.g h1 h2
  convert this using 1
  ring
end PI.UnitaryDimensionFormula.FrameX
