-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.Am_mulVec
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T16:19:46.272083+00:00
-- url     : https://prove2.me/submissions/c6d61c67-f966-4442-a251-11fcf7303314

import Definitions.hex_c4.hex_27.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_LocBCore
import Definitions.hex_86.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PhiMulVec
import Theorems.hex_9f.hex_db.Thm_PI_UnitaryGroupMassFormula_GsFr_Rk_mulVec
import Theorems.hex_dc.hex_65.Thm_PI_UnitaryGroupMassFormula_GsFr_Pm_mulVec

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
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.GsFr
theorem _root_.solution (z z' nu : Fin (2 * r + k + 1) → ℂ) (M : B.Mat k r) (v : Fin (2 * r + k + 1) → ℂ) :
    Am k r z z' nu M *ᵥ v = (v - prW k r z v) +
      Phi k r z z' M *ᵥ (prW k r z v - herm (Hpk k r) (prW k r z v) nu • nu) +
      herm (Hpk k r) (prW k r z v) nu • ev k r z z' M := by
  unfold Am
  simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.one_mulVec, ← Matrix.mulVec_mulVec, Pm_mulVec,
    Rk_mulVec]
end PI.UnitaryGroupMassFormula.GsFr
