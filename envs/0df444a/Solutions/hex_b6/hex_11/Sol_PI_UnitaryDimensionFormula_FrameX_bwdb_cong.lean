-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.bwdb_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:53:09.520624+00:00
-- url     : https://prove2.me/submissions/69cdf028-4425-436a-8615-3d3c99384919

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_77.hex_c6.Thm_P2M_PI_UnitaryDimensionFormula_FrameX_Z_hA_mL__c48b5d770cd6
import Theorems.hex_62.hex_97.Thm_PI_UnitaryDimensionFormula_FrameX_eps_int
import Theorems.hex_05.hex_c7.Thm_PI_UnitaryDimensionFormula_FrameX_epsilon_idempotent_mul
import Theorems.hex_29.hex_2a.Thm_PI_UnitaryDimensionFormula_FrameX_eps_ew
import Theorems.hex_77.hex_81.Thm_PI_UnitaryDimensionFormula_FrameX_Qbw_cong
import Theorems.hex_bd.hex_28.Thm_PI_UnitaryDimensionFormula_NormCutK_frame_Lf
import Theorems.hex_54.hex_d6.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_sub_right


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
theorem _root_.solution (hJ : IdxDJacE) (hE : EgProp X.B.I.F X.B.g e) (u : D.what₂.Word) (i j : Fin D.R.k) :
    ZMod' X.B.I X.B.g (hA X.B.I (X.bwd i) (bv e u j) - if i = j then epsX X e else 0) := by
  have hp : ZMod' X.B.I X.B.g (hA X.B.I (X.bwd i) (Qv X e u (X.bw j)) - hA X.B.I (X.bwd i) (E1 X e • X.bw j)) := by
    rw [← hA_sub_right]
    exact Z_hA_mL' (Qbw_cong hJ hE u j) ((frame_Lf X).2.2.2.2 i)
  rw [hA_smul_right] at hp
  have h1 := Z_smul X.B.I X.B.g (eps_int hE) hp
  have h2 := Z_smul X.B.I X.B.g (eps_int hE) (X.bw_dual i j)
  have e1 : hA X.B.I (X.bwd i) (bv e u j) = epsX X e * hA X.B.I (X.bwd i) (Qv X e u (X.bw j)) := by
    rw [bv, hA_smul_right]
  rw [e1]
  have := Z_add X.B.I X.B.g h1 h2
  convert this using 1
  have h3 := epsilon_idempotent_mul hE.2.1
  have h4 : epsX X e * X.ew = epsX X e := eps_ew
  split_ifs
  · linear_combination (hA X.B.I (X.bwd i) (X.bw j)) * h3 + h4
  · linear_combination (hA X.B.I (X.bwd i) (X.bw j)) * h3
end PI.UnitaryDimensionFormula.FrameX
