-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.ConeHaar.Chol.root_mul_invRoot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T13:28:36.172824+00:00
-- url     : https://prove2.me/submissions/c408a6df-aaba-44fb-a82e-b90dc164662c

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_52.hex_41.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConeMeas
import Definitions.hex_49.hex_76.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SmoothCholeskyFactor
import Theorems.hex_75.hex_d5.Thm_GlobalTheory_CompanionTheory_ConeHaar_Chol_lead_pos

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
theorem _root_.solution {P : Mat (n + 1)} (hP : P.PosDef) :
    Real.sqrt (P 0 0).re * invRoot P = 1 :=
  mul_inv_cancel₀ (Real.sqrt_pos.2 (lead_pos hP)).ne'
end GlobalTheory.CompanionTheory.ConeHaar.Chol
