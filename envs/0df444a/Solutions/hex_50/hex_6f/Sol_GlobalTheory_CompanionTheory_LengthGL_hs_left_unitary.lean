-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LengthGL.hs_left_unitary
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:42:03.328235+00:00
-- url     : https://prove2.me/submissions/0ceaa83a-0383-42ca-a527-7f0f77c02393

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Theorems.hex_37.hex_86.Thm_GlobalTheory_CompanionTheory_LengthGL_hs_eq_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ContDiff ComplexConjugate Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LengthGL
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.LengthGL
theorem _root_.solution {k : Mat n} (hk : kᴴ * k = 1) (x : Mat n) : hs (k * x) = hs x := by
  rw [hs_eq_trace, hs_eq_trace, conjTranspose_mul, Matrix.mul_assoc, trace_mul_comm, Matrix.mul_assoc,
    Matrix.mul_assoc, hk, Matrix.mul_one]
end GlobalTheory.CompanionTheory.LengthGL
