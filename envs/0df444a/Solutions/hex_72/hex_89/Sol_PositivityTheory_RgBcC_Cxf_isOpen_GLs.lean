-- Prove2me | solution 1 for PositivityTheory.RgBcC.Cxf.isOpen_GLs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T12:52:52.386431+00:00
-- url     : https://prove2.me/submissions/e9d31751-ddb6-4b76-8948-5a7b1ff1bb76

import Definitions.hex_ce.hex_57.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_EigLocal
import Definitions.hex_7b.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_ComplexMatrixCalculus_AdjugateDifferentiability_EpowCongr

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.Cxf
open PositivityTheory.RgTw (Mat)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ} {V : Type} [NormedAddCommGroup V] [NormedSpace ℂ V]
namespace PositivityTheory.RgBcC.Cxf
theorem _root_.solution : IsOpen (GLs n) := isOpen_ne_fun continuous_id.matrix_det continuous_const
end PositivityTheory.RgBcC.Cxf
