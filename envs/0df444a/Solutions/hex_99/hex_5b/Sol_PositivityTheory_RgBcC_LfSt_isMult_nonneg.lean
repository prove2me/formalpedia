-- Prove2me | solution 1 for PositivityTheory.RgBcC.LfSt.isMult_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:11:18.153447+00:00
-- url     : https://prove2.me/submissions/dc1da67b-ae89-4d4a-a142-6b9cab8aed94

import Definitions.hex_2a.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_FrameDer
import Definitions.hex_97.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_GLMatrixDerivatives_TwMemGLs
import Theorems.hex_2e.hex_12.Thm_PositivityTheory_RgBcC_LfSt_isBump_zero_of_neg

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
theorem _root_.solution [MeasurableSpace (G n)] {μ : Measure (G n)} {E : KMod n} {k : Mat n → (E.V →L[ℂ] E.V)}
    {val : Inf n → ℂ} {T : ℝ} (h : IsMult μ E k val T) : IsMult μ E k val (max T 0) := by
  obtain ⟨m, c, w, g, ks, hks, hk, hv⟩ := h
  refine ⟨m, c, w, g, ks, fun i => ⟨?_, (hks i).2⟩, hk, hv⟩
  rcases le_or_gt 0 T with hT | hT
  · rw [max_eq_left hT]; exact (hks i).1
  · rw [max_eq_right hT.le]; exact isBump_zero_of_neg (hks i).1 hT
end PositivityTheory.RgBcC.LfSt
