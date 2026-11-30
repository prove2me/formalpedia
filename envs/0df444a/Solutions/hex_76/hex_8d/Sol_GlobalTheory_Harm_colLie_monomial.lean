-- Prove2me | solution 1 for GlobalTheory.Harm.colLie_monomial
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T03:31:54.611502+00:00
-- url     : https://prove2.me/submissions/d6501341-e432-4b73-affc-93e54c6a8ad3

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Definitions.hex_a5.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_SumSmulMemOfSumZpowSmulMem
import Theorems.hex_5a.hex_76.Thm_GlobalTheory_Harm_colLie_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Matrix
open GlobalTheory GlobalTheory.Harm
variable {R : Type*} [CommRing R] {T : Type*} {p q : ℕ} {κ : Type*}
namespace GlobalTheory.Harm
theorem _root_.solution (t : T) (k : κ) (m : Var T p q κ →₀ ℕ) (c : R) :
    colLie R p q t k k (monomial m c) = (colWeight m t k : R) • monomial m c := by
  simp only [colLie_apply, X_mul_pderiv_monomial, colWeight, Int.cast_sub, Int.cast_sum,
    Int.cast_natCast, sub_smul, Finset.sum_smul, Nat.cast_smul_eq_nsmul]
end GlobalTheory.Harm
