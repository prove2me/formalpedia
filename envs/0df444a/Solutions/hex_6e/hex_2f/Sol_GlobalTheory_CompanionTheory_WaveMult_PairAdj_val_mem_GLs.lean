-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WaveMult.PairAdj.val_mem_GLs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T12:04:04.543918+00:00
-- url     : https://prove2.me/submissions/35d14b48-2c40-4ae6-bd8a-cf04fe43f7e3

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_4a.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsMultOfFintype
import Definitions.hex_0e.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InnerIntegralLeft

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped ContDiff ComplexConjugate InnerProductSpace
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
open GlobalTheory.CompanionTheory.WaveMult
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WaveMult GlobalTheory.CompanionTheory.WaveMult.PairAdj
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.WaveMult.PairAdj
theorem _root_.solution (y : G n) : y.val ∈ GLs n := by
  change y.val.det ≠ 0
  exact (Matrix.isUnits_det_units y).ne_zero
end GlobalTheory.CompanionTheory.WaveMult.PairAdj
