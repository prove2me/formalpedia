-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeHaar.Chol.contDiff_entry
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T12:09:55.497071+00:00
-- url     : https://prove2.me/submissions/88f160bb-bda7-45d6-81b7-186979d0127c

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_49.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCholeskyFactor

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Topology Filter
open scoped ContDiff ENNReal ComplexOrder Pointwise
open PositivityTheory.RgTw (Mat G hb)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.ConeHaar
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConeHaar GlobalTheory.CompanionTheory.ConeHaar.Chol
variable {n m k : ℕ}
namespace GlobalTheory.CompanionTheory.ConeHaar.Chol
theorem _root_.solution (i j : Fin m) : ContDiff ℝ ∞ (fun P : Mat m => P i j) :=
  contDiff_apply_apply ℝ ℂ i j
end GlobalTheory.CompanionTheory.ConeHaar.Chol
