-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.Am_fix
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:32:18.942627+00:00
-- url     : https://prove2.me/submissions/3b452800-a640-40b4-9ef9-2fdd830ae487

import Definitions.hex_86.hex_e4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_PhiMulVec
import Definitions.hex_22.hex_2f.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_WbPartOfInWb
import Theorems.hex_b8.hex_80.Thm_PI_UnitaryGroupMassFormula_GsFr_Am_mulVec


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
theorem _root_.solution (z z' nu : Fin (2 * r + k + 1) → ℂ) (M : B.Mat k r) {v : Fin (2 * r + k + 1) → ℂ}
    (hv : prW k r z v = 0) : Am k r z z' nu M *ᵥ v = v := by
  have h0 : herm (Hpk k r) 0 nu = 0 := by simp [herm]
  rw [Am_mulVec, hv]
  simp [h0]
end PI.UnitaryGroupMassFormula.GsFr
