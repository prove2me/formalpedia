-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.zhat_UW
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T13:24:39.494056+00:00
-- url     : https://prove2.me/submissions/ace12220-b0b7-42b5-bcae-2567919befe9

import Definitions.hex_4f.hex_0e.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_AdjugateLastEntrySum
import Definitions.hex_70.hex_e9.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_FixOfPos
import Theorems.hex_8b.hex_fe.Thm_PI_UnitaryGroupMassFormula_GsFr_uw_fvec
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open Matrix
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} {α β : B.Mat k r} (hα : α ∈ UWset k r z) (hβ : β ∈ UWset k r z')
    (y : B.Mat k r) : Zhat k r z z' (α * y * β) = Zhat k r z z' y := by
  funext a b
  simp only [Zhat]
  rw [← mulVec_mulVec, uw_fvec hβ, ← mulVec_mulVec]
  conv_lhs => rw [← uw_fvec hα a]
  rw [Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_UH hα.1]
end PI.UnitaryGroupMassFormula.GsFr
