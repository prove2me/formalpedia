-- Prove2me | solution 1 for GlobalTheory.Harm.HighestUnique.sum_filter_pad
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:04:09.22791+00:00
-- url     : https://prove2.me/submissions/6f2e3f17-b36d-4fab-a110-ed586043a408

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_be.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfPartialSumsNonneg
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowAddGenericRowAddTerm
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ColumnDegreeLe
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProdLeadMinorDiagonal
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Theorems.hex_08.hex_a8.Thm_GlobalTheory_Harm_sum_dite_lt


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix GlobalTheory.Capelli
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.Harm.HighestUnique
variable {K σ : Type*} [Field K]
variable [CharZero K] {p q n : ℕ}
namespace GlobalTheory.Harm.HighestUnique
theorem _root_.solution (hp : p ≤ n) (a : Fin p → ℕ) (i : ℕ) :
    ∑ k ∈ Finset.univ.filter (fun k : Fin n => (k : ℕ) < i),
      (if h : (k : ℕ) < p then (a ⟨k, h⟩ : ℤ) else 0) =
      ∑ j ∈ Finset.univ.filter (fun j : Fin p => (j : ℕ) < i), (a j : ℤ) := by
  rw [Finset.sum_filter, Finset.sum_filter, ← sum_dite_lt hp]
  refine Finset.sum_congr rfl fun k _ => ?_
  split_ifs <;> rfl
end GlobalTheory.Harm.HighestUnique
