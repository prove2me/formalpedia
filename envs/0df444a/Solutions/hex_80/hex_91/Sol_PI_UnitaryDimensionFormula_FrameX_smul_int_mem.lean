-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.smul_int_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:19:08.494183+00:00
-- url     : https://prove2.me/submissions/d357b203-2a0a-43cf-af61-5d509c61caf1

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame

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
theorem _root_.solution {N : Submodule (IntAf X.B.I.F X.B.I.E) (VA X.B.I)} {c : X.B.I.E ⊗[X.B.I.F] Af X.B.I.F}
    (hc : c ∈ IntAf X.B.I.F X.B.I.E) {v : VA X.B.I} (hv : v ∈ N) : c • v ∈ N := by
  have := N.smul_mem (⟨c, hc⟩ : IntAf X.B.I.F X.B.I.E) hv
  rwa [Subring.smul_def] at this
end PI.UnitaryDimensionFormula.FrameX
