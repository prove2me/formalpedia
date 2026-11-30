-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.GelLevi.wordWt_append
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-11-29T19:18:31.91831+00:00
-- url     : https://prove2.me/submissions/ab6bbe8d-412c-4556-bcd9-ca20e22c6652

import Mathlib
import Definitions.hex_73.hex_47.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_LeftEquivariantFunctions_SymZeroCommFrame
import Definitions.hex_ea.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryMemGLs
import Definitions.hex_56.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GelfandOperatorNormal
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
open scoped ContDiff
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GelLevi
open GlobalTheory.CompanionTheory.RCalc (Pw)
variable {R ι M : Type*} [CommRing R] [AddCommGroup M] [Module R M] [DecidableEq ι]

theorem solution (blk : ι → ℕ) (v w : List (ι × ι)) :
    wordWt blk (v ++ w) = wordWt blk v + wordWt blk w := by
  simp [wordWt, List.map_append, List.sum_append]

