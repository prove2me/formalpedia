-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.FlagHerm.IsPr.mul_of_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:45:10.134226+00:00
-- url     : https://prove2.me/submissions/e1702552-40dd-41dc-8b18-f8847fabfd6b

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold
import Definitions.hex_d0.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FlagFieldHolds
import Theorems.hex_47.hex_53.Thm_GlobalTheory_CompanionTheory_FlagHerm_mat_ext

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
namespace IsPr
theorem _root_.solution {P P' : Mat n} {U U' : Set (Fin n → ℂ)} (h : IsPr P U) (h' : IsPr P' U') (hs : U ⊆ U') :
    P' * P = P :=
  mat_ext fun v => by
    rw [← mulVec_mulVec]
    exact (h'.mem _).1 (hs ((h.mem _).2 (by rw [mulVec_mulVec, h.idem])))
end IsPr
end GlobalTheory.CompanionTheory.FlagHerm
