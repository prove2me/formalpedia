-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.congruence_on_idempotent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:00:37.934703+00:00
-- url     : https://prove2.me/submissions/6cec78fe-06db-498c-a0fd-3a233c593fc6

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_2e.hex_3f.Thm_PI_UnitaryDimensionFormula_FrameX_integral_circleChar
import Theorems.hex_dd.hex_25.Thm_PI_UnitaryDimensionFormula_FrameX_idempotent_inv_coprime_nat
import Theorems.hex_80.hex_91.Thm_PI_UnitaryDimensionFormula_FrameX_smul_int_mem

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
theorem _root_.solution (hJ : IdxDJacE) {e : Af X.B.I.F} (hE : EgProp X.B.I.F X.B.g e) {δ : VA X.B.I}
    (h : InAt X.B.I X.B.g X.B.g δ) : E1 X e • δ ∈ mL X.B.I X.B.g := by
  obtain ⟨c, hc, hcδ⟩ := h
  obtain ⟨y, hy, hyE⟩ := idempotent_inv_coprime_nat hJ hE c hc
  have e2 : E1 X e • δ = (E1 X e * y) • ((c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F) • δ) := by
    rw [smul_smul]
    conv_lhs => rw [← hyE]
    ring_nf
  rw [e2]
  exact smul_int_mem (mul_mem (integral_circleChar X hE.1) hy) hcδ
end PI.UnitaryDimensionFormula.FrameX
