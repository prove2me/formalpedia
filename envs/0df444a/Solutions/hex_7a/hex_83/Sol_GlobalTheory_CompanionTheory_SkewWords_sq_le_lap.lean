-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SkewWords.sq_le_lap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T00:14:34.675675+00:00
-- url     : https://prove2.me/submissions/ff544dd6-61bb-428a-a181-f6086d3167a7

import Mathlib
import Definitions.hex_10.hex_68.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ArchimedeanGelfandKernels_WaveSt
import Definitions.hex_6f.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AlgebraEstimateForRegularity
import Theorems.hex_95.hex_d8.Thm_GlobalTheory_CompanionTheory_SkewWords_sum_sq_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SkewWords
variable {V ι : Type} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [Fintype ι]
  (X : ι → Module.End ℂ V)
namespace GlobalTheory.CompanionTheory.SkewWords
theorem _root_.solution (hs : ∀ i u v, ⟪X i u, v⟫_ℂ = -⟪u, X i v⟫_ℂ) (i : ι) (a : V) :
    ‖X i a‖ ^ 2 ≤ (⟪a, lap X a⟫_ℂ).re := by
  rw [← sum_sq_eq X hs]
  exact Finset.single_le_sum (f := fun i => ‖X i a‖ ^ 2) (fun _ _ => by positivity) (mem_univ i)
end GlobalTheory.CompanionTheory.SkewWords
