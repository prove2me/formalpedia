-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.DLm.HBx.uMap_cont
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T12:26:24.468131+00:00
-- url     : https://prove2.me/submissions/1a4e1ec5-1440-456b-b79f-bec3f981f85d

import Definitions.hex_ff.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundHH
import Definitions.hex_99.hex_51.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundV
import Definitions.hex_d7.hex_29.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundW
import Definitions.hex_03.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CompactGroupHaarExists
import Definitions.hex_92.hex_c8.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_DensityLemma_PFibreBoundX

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt Formalism.FourierDecayAlt.C6
open scoped ENNReal NNReal
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.DLm
open PI.UnitaryGroupMassFormula.DLm.HBx
variable {k r : ℕ}
namespace PI.UnitaryGroupMassFormula.DLm.HBx
theorem _root_.solution (z : Fin (2 * r + k + 1) → ℂ) : Continuous fun s : B.Mat k r => C2.uMap k r z s := by
  unfold C2.uMap herm
  refine continuous_pi fun a => continuous_pi fun b => ?_
  by_cases h : a.val < r
  · simp only [dif_pos h]
    exact continuous_const.dotProduct (continuous_const.matrix_mulVec
      (continuous_id.matrix_mulVec continuous_const))
  · simp only [dif_neg h]
    exact (continuous_const.dotProduct (continuous_const.matrix_mulVec
      (continuous_id.matrix_mulVec continuous_const))).div_const _
end PI.UnitaryGroupMassFormula.DLm.HBx
