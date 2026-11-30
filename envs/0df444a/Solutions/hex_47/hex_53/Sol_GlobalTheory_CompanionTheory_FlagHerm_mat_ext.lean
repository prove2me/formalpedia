-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlagHerm.mat_ext
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T23:36:45.317357+00:00
-- url     : https://prove2.me/submissions/23087d66-bb06-448f-b42e-b4d253272404

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_d0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagFieldHolds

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
open scoped ContDiff ComplexConjugate ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FlagHerm
open PositivityTheory.RgTw (Mat)
open PositivityTheory.RgBcC
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
variable {n : ℕ}
namespace GlobalTheory.CompanionTheory.FlagHerm
theorem _root_.solution {A B : Mat n} (h : ∀ v, A *ᵥ v = B *ᵥ v) : A = B :=
  Matrix.mulVec_injective (funext h)
end GlobalTheory.CompanionTheory.FlagHerm
