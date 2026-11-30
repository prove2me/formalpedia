-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.herm_prW_r
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T12:42:16.746974+00:00
-- url     : https://prove2.me/submissions/c67815d4-97cf-4912-b22d-cffea2e755e1

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_06.hex_9e.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_wb_out
import Theorems.hex_04.hex_1f.Thm_PI_UnitaryGroupMassFormula_GsFr_wbPart_mid
import Theorems.hex_16.hex_fb.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_add_r
import Theorems.hex_76.hex_3b.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_smul_r
import Theorems.hex_32.hex_cc.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sub_r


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
    herm (Hpk k r) q (prW k r z v) = herm (Hpk k r) q v := by
  have e1 : herm (Hpk k r) q (v - wbPart k r v) = 0 := herm_wb_out hq.1 (wbPart_mid v)
  have e2 : herm (Hpk k r) q z = 0 := hq.2
  simp only [prW]
  rw [hm_add_r, hm_smul_r, e2, mul_zero, add_zero]
  rw [hm_sub_r, sub_eq_zero] at e1
  exact e1.symm
end PI.UnitaryGroupMassFormula.GsFr
