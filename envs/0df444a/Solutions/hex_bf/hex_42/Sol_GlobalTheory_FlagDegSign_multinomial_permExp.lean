-- Prove2me | solution 1 for GlobalTheory.FlagDegSign.multinomial_permExp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T10:54:37.135514+00:00
-- url     : https://prove2.me/submissions/b7bcd4b4-c770-427f-8c9e-866b811f3d6a

import Mathlib
import Definitions.hex_d7.hex_bf.Def_Formalism_DegreeFormula_PointDegree_PowSum
import Definitions.hex_c9.hex_07.Def_Formalism_DegreeFormula_PointDegree_PermExpInj
import Definitions.hex_ca.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_CurveCl
import Definitions.hex_1f.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagDegreePosRegularDominant
import Theorems.hex_ad.hex_79.Thm_GlobalTheory_FlagDegSign_sum_permExp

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
theorem _root_.solution (σ : ι → Equiv.Perm (Fin N)) :
    (permExp σ).multinomial = (permExp (fun _ : ι => (1 : Equiv.Perm (Fin N)))).multinomial := by
  rw [Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _),
    Finsupp.multinomial_eq_of_support_subset (Finset.subset_univ _)]
  unfold Nat.multinomial
  rw [sum_permExp, sum_permExp, Fintype.prod_prod_type, Fintype.prod_prod_type]
  congr 1
  refine Finset.prod_congr rfl fun τ _ => ?_
  exact Fintype.prod_equiv (σ τ) _ _ (fun i => by simp [permExp])
end GlobalTheory.FlagDegSign
