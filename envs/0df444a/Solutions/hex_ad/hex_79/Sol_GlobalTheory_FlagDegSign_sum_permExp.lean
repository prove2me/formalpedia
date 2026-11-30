-- Prove2me | solution 1 for GlobalTheory.FlagDegSign.sum_permExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:37:13.624435+00:00
-- url     : https://prove2.me/submissions/6cfa2768-ddf2-4d2f-b0ce-5aa333e8f236

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominant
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
open GlobalTheory GlobalTheory.FlagDegSign
variable {ι : Type} [Fintype ι] [DecidableEq ι] {N : ℕ}
omit [DecidableEq ι]
namespace GlobalTheory.FlagDegSign
theorem _root_.solution (σ : ι → Equiv.Perm (Fin N)) : ∑ x, permExp σ x = dimFl ι N := by
  rw [Fintype.sum_prod_type]
  have h : ∀ τ, ∑ i : Fin N, permExp σ (τ, i) = N * (N - 1) / 2 := by
    intro τ
    rw [← Formalism.DegreeFormula.PermutationPointDegree.sum_delta N]
    exact Fintype.sum_equiv (σ τ) _ _ (fun i => by simp [permExp])
  simp [h, dimFl]
end GlobalTheory.FlagDegSign
