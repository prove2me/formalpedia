-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.s_wbPart
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:35:39.768902+00:00
-- url     : https://prove2.me/submissions/37cef8bc-c246-4d50-8eaa-899d23fd7608

import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Definitions.hex_9b.hex_dd.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_SMulVec
import Theorems.hex_48.hex_84.Thm_PI_UnitaryGroupMassFormula_GsFr_sv_iff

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
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.GsFr
open PI.UnitaryGroupMassFormula.DLm.Gram
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {s : Set E}
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution {v : E → Fin (2 * r + k + 1) → ℂ} (hv : Sm v s) : Sm (fun x => wbPart k r (v x)) s := by
  rw [sv_iff]
  intro i
  simp only [wbPart]
  by_cases hc : r ≤ i.val ∧ i.val ≤ r + k
  · simp only [hc, and_self, if_true]
    exact sv_iff.1 hv i
  · simp only [hc, if_false]
    exact contDiffOn_const
end PI.UnitaryGroupMassFormula.GsFr
