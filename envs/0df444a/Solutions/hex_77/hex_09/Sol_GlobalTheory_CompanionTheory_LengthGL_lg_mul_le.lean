-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LengthGL.lg_mul_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T13:39:07.765156+00:00
-- url     : https://prove2.me/submissions/92154663-3193-4889-b96e-a86ffc012fda

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Theorems.hex_1e.hex_7c.Thm_GlobalTheory_CompanionTheory_LengthGL_hs_nonneg
import Theorems.hex_01.hex_c5.Thm_GlobalTheory_CompanionTheory_LengthGL_lg_eq
import Theorems.hex_8f.hex_41.Thm_GlobalTheory_CompanionTheory_LengthGL_hs_mul_le
import Theorems.hex_6b.hex_5c.Thm_GlobalTheory_CompanionTheory_LengthGL_phi_pos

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
theorem _root_.solution (x y : Mat n) : lg (x * y) ≤ lg x + lg y := by
  rw [lg_eq, lg_eq, lg_eq, ← Real.log_mul (phi_pos x).ne' (phi_pos y).ne',
    Matrix.mul_inv_rev]
  refine Real.log_le_log (by have := hs_nonneg (x * y); have := hs_nonneg (y⁻¹ * x⁻¹); linarith) ?_
  have h1 := hs_mul_le x y
  have h2 := hs_mul_le y⁻¹ x⁻¹
  have a := hs_nonneg x
  have b := hs_nonneg x⁻¹
  have c := hs_nonneg y
  have d := hs_nonneg y⁻¹
  nlinarith [mul_nonneg a c, mul_nonneg a d, mul_nonneg b c, mul_nonneg b d]
end GlobalTheory.CompanionTheory.LengthGL
