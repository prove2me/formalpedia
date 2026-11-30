-- Prove2me | solution 1 for GlobalTheory.SmChart.isUnit_two
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T11:16:41.308115+00:00
-- url     : https://prove2.me/submissions/fdfe34a5-ff07-4419-8b09-5370544bc452

import Mathlib
import Definitions.hex_f6.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LinMulti
import Definitions.hex_db.hex_db.Def_Formalism_FormalDegreeBessel_FormalDegreeRatio_GBasic
import Definitions.hex_46.hex_84.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ISmulOneMemUnitaryLie
import Definitions.hex_e8.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SmoothVectorsLieIff
import Theorems.hex_99.hex_db.Thm_Formalism_GradedWeylDivisibility_CoeffHom_pow


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.MainNotions.S GlobalTheory.Ell Filter
open scoped InnerProductSpace ContDiff Topology
open GlobalTheory GlobalTheory.SmChart
variable {n : ℕ}
attribute [local instance] Matrix.linftyOpNormedAddCommGroup Matrix.linftyOpNormedSpace
  Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
namespace GlobalTheory.SmChart
theorem _root_.solution : IsUnit (1 + 1 : Matrix (Fin n) (Fin n) ℂ) := by
  refine (Matrix.isUnit_iff_isUnit_det _).2 ?_
  rw [show (1 + 1 : Matrix (Fin n) (Fin n) ℂ) = (2 : ℂ) • (1 : Matrix (Fin n) (Fin n) ℂ) from
    (two_smul ℂ (1 : Matrix (Fin n) (Fin n) ℂ)).symm, Matrix.det_smul, Matrix.det_one, mul_one]
  exact (IsUnit.mk0 (2 : ℂ) two_ne_zero).pow _
end GlobalTheory.SmChart
