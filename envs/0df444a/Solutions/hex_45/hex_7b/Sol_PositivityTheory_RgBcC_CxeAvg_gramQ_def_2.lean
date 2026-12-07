-- Prove2me | solution 2 for PositivityTheory.RgBcC.CxeAvg.gramQ_def
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T14:07:37.103314+00:00
-- url     : https://prove2.me/submissions/a57bcddb-6990-45e6-b6ad-eb8078e85343

import Definitions.hex_47.hex_c3.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_IntegralMulRightHaar
import Definitions.hex_d2.hex_ba.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_HaarGramPositivity_HasCompactSupportUK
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
theorem solution (lam : Fin n → ℤ) : gramQ lam = ∫ k, Fk lam k ∂(Measure.haar : Measure (UK n)) := by 
  first | rfl | (ext; rfl) | (ext _; rfl) | (ext _ _; rfl)
