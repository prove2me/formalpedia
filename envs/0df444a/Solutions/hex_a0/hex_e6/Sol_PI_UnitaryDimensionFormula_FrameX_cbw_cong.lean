-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.cbw_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:53:14.640574+00:00
-- url     : https://prove2.me/submissions/828989b3-4b33-4fe0-bdd2-53fce38a13dc

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_66.hex_1e.Thm_PI_UnitaryDimensionFormula_FrameX_hermitian_idempotent_smul_left
import Theorems.hex_09.hex_9d.Thm_PI_UnitaryDimensionFormula_FrameX_sub_hA_left
import Theorems.hex_62.hex_97.Thm_PI_UnitaryDimensionFormula_FrameX_eps_int
import Theorems.hex_05.hex_c7.Thm_PI_UnitaryDimensionFormula_FrameX_epsilon_idempotent_mul
import Theorems.hex_29.hex_2a.Thm_PI_UnitaryDimensionFormula_FrameX_eps_ew
import Theorems.hex_b6.hex_03.Thm_PI_UnitaryDimensionFormula_FrameX_Qbwd_cong
import Theorems.hex_6c.hex_04.Thm_PI_UnitaryDimensionFormula_NormCutK_Z_hA_mL
import Theorems.hex_bd.hex_28.Thm_PI_UnitaryDimensionFormula_NormCutK_frame_Lf
import Theorems.hex_5e.hex_ee.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_smul_left
import Theorems.hex_8d.hex_40.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_sigA_sigA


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
theorem _root_.solution (hJ : IdxDJacE) (hE : EgProp X.B.I.F X.B.g e) (u : D.what₂.Word) (l j : Fin D.R.k) :
    ZMod' X.B.I X.B.g (hA X.B.I (cv e u l) (X.bw j) - if l = j then epsX X e else 0) := by
  have hp : ZMod' X.B.I X.B.g (hA X.B.I (Qv X e u (X.bwd l)) (X.bw j) - hA X.B.I (E1 X e • X.bwd l) (X.bw j)) := by
    rw [sub_hA_left (Qv X e u (X.bwd l)) (E1 X e • X.bwd l) (X.bw j), add_sub_cancel_right]
    exact Z_hA_mL X (Qbwd_cong hJ hE u l) ((frame_Lf X).2.2.2.1 j)
  rw [hermitian_idempotent_smul_left] at hp
  have h1 := Z_smul X.B.I X.B.g (eps_int hE) hp
  have h2 := Z_smul X.B.I X.B.g (eps_int hE) (X.bw_dual l j)
  have e1 : hA X.B.I (cv e u l) (X.bw j) = epsX X e * hA X.B.I (Qv X e u (X.bwd l)) (X.bw j) := by
    rw [cv, hA_smul_left, sigA_sigA]
  rw [e1]
  have := Z_add X.B.I X.B.g h1 h2
  convert this using 1
  have h3 := epsilon_idempotent_mul hE.2.1
  have h4 : epsX X e * X.ew = epsX X e := eps_ew
  split_ifs
  · linear_combination (hA X.B.I (X.bwd l) (X.bw j)) * h3 + h4
  · linear_combination (hA X.B.I (X.bwd l) (X.bw j)) * h3
end PI.UnitaryDimensionFormula.FrameX
