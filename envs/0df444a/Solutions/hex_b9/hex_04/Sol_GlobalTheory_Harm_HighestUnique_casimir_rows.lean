-- Prove2me | solution 1 for GlobalTheory.Harm.HighestUnique.casimir_rows
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:24:23.445819+00:00
-- url     : https://prove2.me/submissions/650ed1d3-4326-41c0-8103-1b82151a8d36

import Mathlib
import Definitions.hex_eb.hex_41.Def_Development_AbelianVarietyTheory_Definitions_ThetaValues_ExistsMemRowHighestTotalDegreeEqTwo
import Definitions.hex_bc.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_CommuteRowOpRightMixedOp
import Definitions.hex_a4.hex_83.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_Sl2NonnegWeightOfHighestWeightVector
import Definitions.hex_be.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_EqZeroOfPartialSumsNonneg
import Definitions.hex_0b.hex_16.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_RowAddGenericRowAddTerm
import Definitions.hex_5d.hex_32.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ColumnDegreeLe
import Definitions.hex_60.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ProdLeadMinorDiagonal
import Definitions.hex_95.hex_14.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsEqMulProdMinors
import Theorems.hex_11.hex_18.Thm_GlobalTheory_Harm_HighestUnique_rowOp_self
import Theorems.hex_6c.hex_f3.Thm_GlobalTheory_Capelli_polar_apply
import Theorems.hex_1b.hex_4c.Thm_GlobalTheory_Capelli_rowOp_apply
import Theorems.hex_b9.hex_e1.Thm_GlobalTheory_Capelli_rowOp_lie
import Theorems.hex_3d.hex_e2.Thm_GlobalTheory_casimir_on_highest
import Theorems.hex_fb.hex_94.Thm_GlobalTheory_rowAdd_invariant_iff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Capelli.polar_apply



set_option autoImplicit false
open MvPolynomial Matrix GlobalTheory.Capelli
open GlobalTheory GlobalTheory.Harm
open GlobalTheory.Harm.HighestUnique
variable {K σ : Type*} [Field K]
variable [CharZero K] {p q n : ℕ}
namespace GlobalTheory.Harm.HighestUnique
theorem _root_.solution [DecidableEq σ] (z : Fin p × Fin n → σ) (hz : Function.Injective z)
    {P : MvPolynomial σ K} (l : Fin p → ℕ) (hrow : ∀ a, ∀ m ∈ P.support, ∑ k, m (z (a, k)) = l a)
    (hinv : ∀ a b : Fin p, a < b → ∀ t : K,
      bind₁ (fun s => X s + ∑ k, if s = z (b, k) then C t * X (z (a, k)) else 0) P = P) :
    ∑ a, ∑ b, rowOp K z a b (rowOp K z b a P) + ((n : K) - (p : K)) • ∑ a, rowOp K z a a P =
      ((∑ i : Fin p, (l i : ℤ) * (l i + p - 1 - 2 * (i : ℕ)) + ((n : ℤ) - p) * ∑ i, (l i : ℤ) : ℤ) : K)
        • P := by
  rw [casimir_on_highest (rowOp K z) (rowOp_lie z hz) P (fun i => l i) ?_
    fun a => rowOp_self z (hrow a)]
  · simp only [fun a => rowOp_self z (hrow a), ← Finset.sum_smul, smul_smul, ← add_smul]
    congr 1
    push_cast
    rfl
  · intro a b hab
    rw [rowOp_apply]
    exact ((rowAdd_invariant_iff (fun k => z (a, k)) (fun k => z (b, k))
      (fun k l e => by simpa using hz e)
      (fun k l e => hab.ne (congrArg Prod.fst (hz e))) P).out 1 2).1 (hinv a b hab)
end GlobalTheory.Harm.HighestUnique
