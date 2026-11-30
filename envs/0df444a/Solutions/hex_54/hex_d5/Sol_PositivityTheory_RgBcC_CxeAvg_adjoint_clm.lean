-- Prove2me | solution 1 for PositivityTheory.RgBcC.CxeAvg.adjoint_clm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:15:05.101715+00:00
-- url     : https://prove2.me/submissions/f7307eb5-c03e-403a-a459-da265491e75a

import Definitions.hex_d2.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_HasCompactSupportUK
import Definitions.hex_c2.hex_39.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_GramStrictPos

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
theorem _root_.solution (lam : Fin n → ℤ) (U : Matrix (Ix n lam) (Ix n lam) ℂ) :
    ContinuousLinearMap.adjoint (clm lam U) = clm lam (star U) := by
  unfold clm
  rw [← ContinuousLinearMap.star_eq_adjoint]
  exact (map_star toEuclideanCLM U).symm
end PositivityTheory.RgBcC.CxeAvg
