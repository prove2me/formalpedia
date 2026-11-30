-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.inv_mem_GLs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:11:16.569402+00:00
-- url     : https://prove2.me/submissions/c032d646-6446-4365-868b-b9a33b342a6a

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_97.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_TwMemGLs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Filter
open scoped ContDiff ComplexConjugate Topology
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.LfSt
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace PositivityTheory.RgBcC.LfSt
theorem _root_.solution {x : Mat n} (hx : x ∈ GLs n) : x⁻¹ ∈ GLs n := by
  have hu : IsUnit x.det := isUnit_iff_ne_zero.2 hx
  exact (Matrix.isUnit_nonsing_inv_det x hu).ne_zero
end PositivityTheory.RgBcC.LfSt
