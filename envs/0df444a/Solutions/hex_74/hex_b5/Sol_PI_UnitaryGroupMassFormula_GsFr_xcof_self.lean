-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.GsFr.xcof_self
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:06:26.039763+00:00
-- url     : https://prove2.me/submissions/8b0244f3-f9db-4a46-bff4-a5ac4c1c2f90

import Definitions.hex_a9.hex_e1.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_GsFramesOfLoc
import Definitions.hex_f9.hex_70.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_GramSchmidtFrames_XiHermitianCofactorDet
import Theorems.hex_6b.hex_75.Thm_PI_UnitaryGroupMassFormula_GsFr_fv_last
import Theorems.hex_01.hex_f0.Thm_PI_UnitaryGroupMassFormula_GsFr_fv_X
import Theorems.hex_fa.hex_b2.Thm_PI_UnitaryGroupMassFormula_GsFr_fv_hi
import Theorems.hex_26.hex_7a.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_herm_UH
import Theorems.hex_41.hex_9e.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_X_gen
import Theorems.hex_f9.hex_24.Thm_PI_UnitaryGroupMassFormula_GsFr_herm_wb_X
import Theorems.hex_9c.hex_f8.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sum_l
import Theorems.hex_23.hex_ed.Thm_PI_UnitaryGroupMassFormula_GsFr_hm_sum_r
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
theorem _root_.solution {z z' : Fin (2 * r + k + 1) → ℂ} (hz' : C2.StdZ k r z') {y : B.Mat k r} (hy : y ∈ B.GV k r) :
    herm (Hpk k r) (xcof k r z z' y) (xcof k r z z' y) =
      (Zhat k r z z' y).adjugate (Fin.last r) (Fin.last r) *
        (star ((Zhat k r z z' y).adjugate (Fin.last r) (Fin.last r)) * herm (Hpk k r) z' z') := by
  unfold xcof
  rw [hm_sum_l]
  simp_rw [hm_sum_r, Formalism.FourierDecayAlt.P.TwoByOneBlock.herm_UH hy]
  rw [Finset.sum_eq_single (Fin.last r)]
  · rw [Finset.sum_eq_single (Fin.last r)]
    · rw [fv_last]
    · intro b' _ hb'
      rw [fv_last, herm_wb_X (fv_X z' b' hb') (wb_hi hz'.1), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun b' _ => ?_)
    rw [herm_X_gen (fv_X z' b hb) (fv_hi hz'.1 b'), mul_zero]
  · intro h; exact absurd (Finset.mem_univ _) h
end PI.UnitaryGroupMassFormula.GsFr
