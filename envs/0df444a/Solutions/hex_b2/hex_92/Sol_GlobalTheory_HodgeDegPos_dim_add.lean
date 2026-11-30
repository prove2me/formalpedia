-- Prove2me | solution 1 for GlobalTheory.HodgeDegPos.dim_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T11:08:23.454885+00:00
-- url     : https://prove2.me/submissions/517683d7-74e9-4e5e-8170-f092972c7b56

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_81.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApolMonomialLeft
import Theorems.hex_d8.hex_70.Thm_GlobalTheory_HodgeDegPos_card_fin_filter
import Theorems.hex_77.hex_34.Thm_Formalism_DegreeFormula_PermutationPointDegree_sum_delta


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.DegreeFormula GlobalTheory.FlagPoly
noncomputable section
open GlobalTheory GlobalTheory.HodgeDegPos
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]
namespace GlobalTheory.HodgeDegPos
theorem _root_.solution (j : ℕ) (hj : j ≤ N) : dimFl ι N = dimGr ι N j + ∑ x, fibExp ι N j x := by
  have h1 : ∑ i : Fin N, (if (i : ℕ) < j then N - j else 0) = j * (N - j) := by
    rw [← Finset.sum_filter, Finset.sum_const, card_fin_filter (fun i => i < j) 0 j hj (by omega)]
    simp
  rw [Fintype.sum_prod_type, dimFl, dimGr, ← PermutationPointDegree.sum_delta, ← h1]
  simp only [fibExp, Finset.sum_const, Finset.card_univ, smul_eq_mul]
  rw [← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  split_ifs <;> omega
end GlobalTheory.HodgeDegPos
