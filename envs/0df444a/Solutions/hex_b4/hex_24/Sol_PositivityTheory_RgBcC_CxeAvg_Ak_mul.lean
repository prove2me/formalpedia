-- Prove2me | solution 1 for PositivityTheory.RgBcC.CxeAvg.Ak_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T13:01:12.479587+00:00
-- url     : https://prove2.me/submissions/eebc820e-7818-4650-8746-f325b6f163e5

import Definitions.hex_47.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_IntegralMulRightHaar
import Definitions.hex_d2.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_HasCompactSupportUK
import Theorems.hex_4f.hex_c8.Thm_PositivityTheory_RgBcC_CxeAvg_isUnit_det_unitary


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.CxeAvg
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.CxeAvg
theorem _root_.solution (hF : MatrixFrechetDerivativeAtZeroLaws) (lam : Fin n → ℤ) (k k' : UK n) : Ak lam (k * k') = Ak lam k * Ak lam k' := by
  unfold Ak
  rw [Submonoid.coe_mul, (hF n lam).2.1 _ _ (isUnit_det_unitary k) (isUnit_det_unitary k')]
  exact map_mul toEuclideanCLM _ _
end PositivityTheory.RgBcC.CxeAvg
