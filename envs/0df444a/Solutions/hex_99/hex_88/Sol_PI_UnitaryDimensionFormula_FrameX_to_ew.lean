-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.to_ew
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T16:00:22.830465+00:00
-- url     : https://prove2.me/submissions/1b2d6b64-c6fa-487b-be70-1941dcb9bd09

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_2e.hex_3f.Thm_PI_UnitaryDimensionFormula_FrameX_integral_circleChar
import Theorems.hex_1a.hex_c4.Thm_PI_UnitaryDimensionFormula_FrameX_Zfix
import Theorems.hex_0c.hex_0a.Thm_PI_UnitaryDimensionFormula_FrameX_eps_eq
import Theorems.hex_05.hex_c7.Thm_PI_UnitaryDimensionFormula_FrameX_epsilon_idempotent_mul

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
theorem _root_.solution (hE : EgProp X.B.I.F X.B.g e) {c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F} (hc : c ∈ IntAf X.B.I.F X.B.I.E) (b : Prop) [Decidable b]
    (h : ZMod' X.B.I X.B.g (c - if b then epsX X e else 0)) : ZMod' X.B.I X.B.g (c - if b then X.ew else 0) := by
  refine Zfix hE (sub_mem hc (by split_ifs; exacts [X.ew_int, zero_mem _])) ?_
  have h1 := Z_smul X.B.I X.B.g (integral_circleChar X hE.1) h
  convert h1 using 1
  have h3 : E1 X e * epsX X e = epsX X e := by rw [mul_comm]; exact epsilon_idempotent_mul hE.2.1
  split_ifs
  · rw [mul_sub, mul_sub, h3, eps_eq]
  · ring
end PI.UnitaryDimensionFormula.FrameX
