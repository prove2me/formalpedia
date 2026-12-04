-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.Qv_Lf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T16:36:29.183189+00:00
-- url     : https://prove2.me/submissions/06e43e2c-b243-417f-acbf-d1a2c142974b

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_80.hex_91.Thm_PI_UnitaryDimensionFormula_FrameX_smul_int_mem
import Theorems.hex_57.hex_f2.Thm_PI_UnitaryDimensionFormula_FrameX_eh_Lf
import Theorems.hex_ce.hex_a5.Thm_PI_UnitaryDimensionFormula_FrameX_fh_Lf
import Theorems.hex_cb.hex_26.Thm_PI_UnitaryDimensionFormula_FrameX_zh_Lf
import Theorems.hex_25.hex_71.Thm_PI_UnitaryDimensionFormula_unitaryCongruence_hA_int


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
theorem _root_.solution {y : VA X.B.I} (hy : y ∈ X.B.I.Lf) : Qv X e u y ∈ X.B.I.Lf := by
  unfold Qv FrameAlg.Q
  have hi : ∀ x w, x ∈ X.B.I.Lf → w ∈ X.B.I.Lf → Formalism.UG.hform (sigA X.B.I) (JA X.B.I) x w ∈ IntAf X.B.I.F X.B.I.E :=
    fun x w hx hw => hA_int X.B.I hx hw
  refine X.B.I.Lf.add_mem (smul_int_mem (neg_mem (hi _ _ (zh_Lf hJ hE u) (zh_Lf hJ hE u)))
    (X.B.I.Lf.sub_mem hy (Submodule.sum_mem _ fun a _ => X.B.I.Lf.add_mem ?_ ?_)))
    (smul_int_mem (hi _ _ (zh_Lf hJ hE u) hy) (zh_Lf hJ hE u))
  · exact smul_int_mem (hi _ _ (fh_Lf hJ hE a) hy) (eh_Lf hJ hE a)
  · exact smul_int_mem (hi _ _ (eh_Lf hJ hE a) hy) (fh_Lf hJ hE a)
end PI.UnitaryDimensionFormula.FrameX
