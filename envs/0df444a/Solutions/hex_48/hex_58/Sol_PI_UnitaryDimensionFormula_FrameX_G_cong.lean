-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.G_cong
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T19:53:05.565418+00:00
-- url     : https://prove2.me/submissions/01334666-be4e-4af7-9b71-1458848a0de5

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_2e.hex_3f.Thm_PI_UnitaryDimensionFormula_FrameX_integral_circleChar
import Theorems.hex_80.hex_91.Thm_PI_UnitaryDimensionFormula_FrameX_smul_int_mem
import Theorems.hex_79.hex_b2.Thm_PI_UnitaryDimensionFormula_FrameX_hermitian_idempotent_smul
import Theorems.hex_58.hex_64.Thm_PI_UnitaryDimensionFormula_FrameX_Qv_Lf
import Theorems.hex_2a.hex_a4.Thm_PI_UnitaryDimensionFormula_FrameX_Z_pair
import Theorems.hex_62.hex_97.Thm_PI_UnitaryDimensionFormula_FrameX_eps_int
import Theorems.hex_0c.hex_d1.Thm_PI_UnitaryDimensionFormula_FrameX_eps_idem
import Theorems.hex_05.hex_c7.Thm_PI_UnitaryDimensionFormula_FrameX_epsilon_idempotent_mul
import Theorems.hex_29.hex_2a.Thm_PI_UnitaryDimensionFormula_FrameX_eps_ew
import Theorems.hex_77.hex_81.Thm_PI_UnitaryDimensionFormula_FrameX_Qbw_cong
import Theorems.hex_b6.hex_03.Thm_PI_UnitaryDimensionFormula_FrameX_Qbwd_cong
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
    ZMod' X.B.I X.B.g (hA X.B.I (cv e u l) (bv e u j) - if l = j then epsX X e else 0) := by
  have hp := Z_pair (Qbwd_cong hJ hE u l) (Qbw_cong hJ hE u j) (Qv_Lf hJ hE u ((frame_Lf X).2.2.2.1 j))
    (smul_int_mem (integral_circleChar X hE.1) ((frame_Lf X).2.2.2.2 l))
  rw [hermitian_idempotent_smul hE.2.1] at hp
  have h1 := Z_smul X.B.I X.B.g (eps_int hE) hp
  have h2 := Z_smul X.B.I X.B.g (eps_int hE) (X.bw_dual l j)
  have e1 : hA X.B.I (cv e u l) (bv e u j) = epsX X e * hA X.B.I (Qv X e u (X.bwd l)) (Qv X e u (X.bw j)) := by
    rw [cv, bv, hA_smul_left, hA_smul_right, sigA_sigA, ← mul_assoc, eps_idem hE.2.1]
  rw [e1]
  have := Z_add X.B.I X.B.g h1 h2
  convert this using 1
  have h3 := epsilon_idempotent_mul hE.2.1
  have h4 : epsX X e * X.ew = epsX X e := eps_ew
  split_ifs
  · linear_combination (hA X.B.I (X.bwd l) (X.bw j)) * h3 + h4
  · linear_combination (hA X.B.I (X.bwd l) (X.bw j)) * h3
end PI.UnitaryDimensionFormula.FrameX
