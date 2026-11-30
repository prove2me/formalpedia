-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.fcIndep_det_ne_zero_of_rank
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T10:15:08.600649+00:00
-- url     : https://prove2.me/submissions/06403ad2-0d8f-4fbe-be97-b18374059572

import Mathlib
import Definitions.hex_50.hex_01.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FcIndepDetNeZeroOfRank

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
namespace GlobalTheory.CompanionTheory.Ar.Flat
theorem _root_.solution {n : ℕ} (B : Matrix (Fin n) (Fin n) ℂ) (h : B.rank = n) :
    B.det ≠ 0 := by
  have hs : Function.Surjective B.mulVecLin := by
    rw [← LinearMap.range_eq_top]
    apply Submodule.eq_top_of_finrank_eq
    simpa [Matrix.rank] using h
  have hu : IsUnit B := Matrix.mulVec_surjective_iff_isUnit.mp hs
  exact ((Matrix.isUnit_iff_isUnit_det B).mp hu).ne_zero
end GlobalTheory.CompanionTheory.Ar.Flat
