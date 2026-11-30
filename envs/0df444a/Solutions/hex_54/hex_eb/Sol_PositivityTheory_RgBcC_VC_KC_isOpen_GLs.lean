-- Prove2me | solution 1 for PositivityTheory.RgBcC.VC.KC.isOpen_GLs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T15:41:07.84565+00:00
-- url     : https://prove2.me/submissions/1ea1e8d7-adf4-4ae7-b41d-58631ecfb58c

import Definitions.hex_34.hex_0a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_IntSmooth
import Definitions.hex_74.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GelfandFlags_KerComm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset Set
open scoped ContDiff ComplexConjugate
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.VC
open PositivityTheory.RgBcC
open PositivityTheory.RgTw (Mat G th tw hb)
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open PositivityTheory.RgBcC.VC.KC
variable {n : ℕ}
namespace PositivityTheory.RgBcC.VC.KC
theorem _root_.solution : IsOpen (GLs n) := by
  have : GLs n = (fun g : Mat n => g.det) ⁻¹' {0}ᶜ := by
    ext g; rfl
  rw [this]
  exact isOpen_compl_singleton.preimage (Continuous.matrix_det continuous_id)
end PositivityTheory.RgBcC.VC.KC
