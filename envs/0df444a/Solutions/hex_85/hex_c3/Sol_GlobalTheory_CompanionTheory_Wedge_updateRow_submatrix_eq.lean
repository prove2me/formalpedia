-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Wedge.updateRow_submatrix_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-24T13:56:05.881395+00:00
-- url     : https://prove2.me/submissions/db15c8d2-9862-428e-8a12-3a4d8d311354

import Mathlib
import Definitions.hex_29.hex_49.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_WedgeSub
import Definitions.hex_32.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairingBoundFinitePlaces

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.Rg.BcB.D1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Wedge
namespace GlobalTheory.CompanionTheory.Wedge
theorem _root_.solution {K ι κ : Type} [DecidableEq ι] [DecidableEq κ]
    (U : Matrix ι κ K) (s : κ → ι) (k : κ) (i : ι) :
    (U.submatrix s id).updateRow k (U i) = U.submatrix (Function.update s k i) id := by
  ext j l
  by_cases h : j = k
  · subst h
    simp [Matrix.updateRow_apply, Function.update_self]
  · simp [Matrix.updateRow_apply, h, Function.update_of_ne h]
end GlobalTheory.CompanionTheory.Wedge
