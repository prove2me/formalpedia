-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.herm_prW_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:50:36.867416+00:00
-- url     : https://prove2.me/submissions/d4559c0b-b1fa-4908-b497-bcc471d8209c

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_7d.hex_1c.Thm_PI_UnitaryGroupMassFormula_GsFr_hH_ct
import Theorems.hex_a5.hex_ab.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_prW_r
import Theorems.hex_01.hex_0c.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_symm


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
theorem _root_.solution {z q : Fin (2 * r + k + 1) → ℂ} (hq : q ∈ Wsp k r z) (v : Fin (2 * r + k + 1) → ℂ) :
    herm (Hpk k r) (prW k r z v) q = herm (Hpk k r) v q := by
  rw [hm_symm _ hH_ct q (prW k r z v), herm_prW_r hq]
  exact (hm_symm _ hH_ct q v).symm
end PI.UnitaryGroupMassFormula.GsFr
