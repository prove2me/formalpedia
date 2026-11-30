-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.herm_add_X
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T14:31:13.436253+00:00
-- url     : https://prove2.me/submissions/fda104db-d8ae-46aa-9a2f-43f0340796cc

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_30.hex_4e.Thm_PI_UnitaryGroupMassFormula_GsFr_X_hi
import Theorems.hex_41.hex_9e.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_X_gen
import Theorems.hex_f9.hex_24.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_wb_X
import Theorems.hex_9f.hex_10.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_l
import Theorems.hex_16.hex_fb.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_r
import Theorems.hex_cb.hex_71.Thm_PI_UnitaryGroupMassFormula_GsFr_wb_hi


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
theorem _root_.solution {p q x x' : Fin (2 * r + k + 1) → ℂ} (hp : inWb k r p) (hq : inWb k r q)
    (hx : x ∈ Xsp k r) (hx' : x' ∈ Xsp k r) :
    herm (Hpk k r) (p + x) (q + x') = herm (Hpk k r) p q := by
  rw [hm_add_l, hm_add_r, hm_add_r, herm_wb_X hx' (wb_hi hp), herm_X_gen hx (wb_hi hq),
    herm_X_gen hx (X_hi hx')]
  simp
end PI.UnitaryGroupMassFormula.GsFr
