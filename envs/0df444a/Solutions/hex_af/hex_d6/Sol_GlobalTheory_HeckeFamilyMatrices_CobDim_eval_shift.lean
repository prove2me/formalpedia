-- Prove2me | solution 1 for GlobalTheory.HeckeFamilyMatrices.CobDim.eval_shift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T16:32:01.005609+00:00
-- url     : https://prove2.me/submissions/955d59cd-ade2-4d2d-8106-158708dbd31f

import Mathlib
import Definitions.hex_2a.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsDCReps
import Definitions.hex_9d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinrankEichlerShimuraCoboundariesOfGammaLe
import Theorems.hex_11.hex_6e.Thm_GlobalTheory_HeckeFamilyMatrices_CobDim_eval_polySlash
import Theorems.hex_85.hex_06.Thm_GlobalTheory_HeckeFamilyMatrices_CobDim_natDeg_lt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.HeckeFamilyMatrices Polynomial UpperHalfPlane
open scoped MatrixGroups ModularForm
open scoped Manifold
open GlobalTheory GlobalTheory.HeckeFamilyMatrices GlobalTheory.HeckeFamilyMatrices.CobDim
namespace GlobalTheory.HeckeFamilyMatrices.CobDim
theorem _root_.solution {w M : ℕ} {p : ℂ[X]} (hp : p ∈ degreeLT ℂ (w + 1))
    (h : slP w (mat (upU M)) p = p) (x : ℂ) : p.eval (x + M) = p.eval x := by
  have h1 := eval_polySlash w (mat (upU M)) p x
  rw [h] at h1
  rw [h1, eval_eq_sum_range' (natDeg_lt hp)]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [upU, mat, add_comm]
end GlobalTheory.HeckeFamilyMatrices.CobDim
