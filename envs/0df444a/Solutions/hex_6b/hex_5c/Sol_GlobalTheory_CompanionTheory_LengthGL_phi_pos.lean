-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LengthGL.phi_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T12:07:56.069666+00:00
-- url     : https://prove2.me/submissions/aa51e141-08b6-4e11-8398-7ad5d0a15bc0

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_CompanionTheory_LengthGL_hs_nonneg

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
theorem _root_.solution (y : Mat n) : 0 < 1 + (hs y + hs y⁻¹) := by
  have := hs_nonneg y
  have := hs_nonneg y⁻¹
  linarith
end GlobalTheory.CompanionTheory.LengthGL
