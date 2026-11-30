-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LengthGL.sq_entry_le_hs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:04:29.903781+00:00
-- url     : https://prove2.me/submissions/e080f08f-2de8-46c5-9704-1827cb39c45c

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_d0.hex_1a.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_KTypeLemma_RightHolRightHolEq
import Definitions.hex_78.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LengthFunctionFactsHold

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
theorem _root_.solution (y : Mat n) (a b : Fin n) : ‖y a b‖ ^ 2 ≤ hs y :=
  calc ‖y a b‖ ^ 2 ≤ ∑ b, ‖y a b‖ ^ 2 :=
        single_le_sum (f := fun b => ‖y a b‖ ^ 2) (fun _ _ => by positivity) (mem_univ b)
    _ ≤ hs y := single_le_sum (f := fun a => ∑ b, ‖y a b‖ ^ 2)
        (fun _ _ => sum_nonneg fun _ _ => by positivity) (mem_univ a)
end GlobalTheory.CompanionTheory.LengthGL
