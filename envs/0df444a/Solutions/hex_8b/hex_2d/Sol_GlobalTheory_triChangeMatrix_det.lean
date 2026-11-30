-- Prove2me | solution 1 for GlobalTheory.triChangeMatrix_det
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T13:36:31.49286+00:00
-- url     : https://prove2.me/submissions/0308bf22-c854-4a01-959a-2994338590d8

import Mathlib
import Definitions.hex_60.hex_dd.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_ConjSymm
import Definitions.hex_82.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GramDetSnocTriangular

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.GeometryOfNumbersTheory
open scoped Matrix
open GlobalTheory
variable {K : Type} [Field K] {V : Type} [AddCommGroup V] [Module K V]
namespace GlobalTheory
theorem _root_.solution {i : ℕ} (d : Fin i → K) (c : Fin (i + 1) → K) :
    (triChangeMatrix d c).det = (∏ j, d j) * c (Fin.last i) := by
  have hT : (triChangeMatrix d c).BlockTriangular id := by
    intro k j hjk
    simp only [id] at hjk
    induction j using Fin.lastCases with
    | last => exact absurd hjk (not_lt.2 (Fin.le_last k))
    | cast j =>
      simp only [triChangeMatrix, Matrix.of_apply, Fin.snoc_castSucc]
      rw [if_neg (ne_of_gt hjk)]
  rw [Matrix.det_of_upperTriangular hT, Fin.prod_univ_castSucc]
  simp [triChangeMatrix]
end GlobalTheory
