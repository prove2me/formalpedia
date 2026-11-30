-- Prove2me | solution 1 for GlobalTheory.PolyEntryMul.totalDegree_subst
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:30:41.948606+00:00
-- url     : https://prove2.me/submissions/0949f9bc-45cd-4dec-9c77-a34b643d273d

import Mathlib
import Definitions.hex_76.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsPolyEntriesConjLeftRightMul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open GlobalTheory GlobalTheory.PolyEntryMul
namespace GlobalTheory.PolyEntryMul
theorem _root_.solution {n : ℕ} (a b : Matrix (Fin n) (Fin n) ℂ) (i) :
    (subst a b i).totalDegree ≤ 1 := by
  rcases i with z | z <;>
  · refine totalDegree_finsetSum_le fun k _ => totalDegree_finsetSum_le fun l _ => ?_
    refine (totalDegree_mul _ _).trans ?_
    rw [totalDegree_C, totalDegree_X]
end GlobalTheory.PolyEntryMul
