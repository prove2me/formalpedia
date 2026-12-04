-- Prove2me | solution 1 for PI.UnitaryDimensionFormula.FrameX.fixV_perp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T19:08:54.260713+00:00
-- url     : https://prove2.me/submissions/6c6ed2ce-503a-4eb7-8664-f363430ce4ee

import Mathlib
import Definitions.hex_5d.hex_99.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsSplitFrame
import Definitions.hex_86.hex_a3.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvAlg
import Definitions.hex_31.hex_bb.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IsUnitDetLeviM
import Definitions.hex_5e.hex_7f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_Transp
import Definitions.hex_73.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_RankTwoDimensionFormula_IdxDcvFrame
import Theorems.hex_66.hex_1e.Thm_PI_UnitaryDimensionFormula_FrameX_hermitian_idempotent_smul_left
import Theorems.hex_09.hex_6e.Thm_PI_UnitaryDimensionFormula_FrameX_Qv_perp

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
theorem _root_.solution (hS : IdxDSig) {e : Af X.B.I.F} (he : e * e = e) (u : D.what₂.Word) (y w : VA X.B.I)
    (hw : w ∈ fixV X u) : E1 X e * hA X.B.I w (Qv X e u y) = 0 := by
  obtain ⟨h1, h2, h3⟩ := Qv_perp hS he u y
  rw [← hermitian_idempotent_smul_left]
  rcases hw with (⟨a, rfl⟩ | ⟨a, rfl⟩) | hz
  · exact h1 a
  · exact h2 a
  · rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact h3
end PI.UnitaryDimensionFormula.FrameX
