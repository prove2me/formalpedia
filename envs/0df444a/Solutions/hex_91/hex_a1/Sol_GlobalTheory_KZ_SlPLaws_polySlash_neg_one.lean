-- Prove2me | solution 1 for GlobalTheory.KZ.SlPLaws.polySlash_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T11:48:23.378952+00:00
-- url     : https://prove2.me/submissions/896cabc0-f139-428a-8420-ae5771361fe1

import Mathlib
import Definitions.hex_62.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRootOne
import Definitions.hex_2f.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EigenOfTwoStep
import Definitions.hex_dd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TwoVarPolySubstMatrixBasicLaws
import Theorems.hex_ae.hex_67.Thm_GlobalTheory_KZ_SlPLaws_slP_X
import Theorems.hex_15.hex_fc.Thm_GlobalTheory_KZ_Betti_mem_potSub
import Theorems.hex_32.hex_3e.Thm_GlobalTheory_KZ_Betti_mem_trivSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.KZ.Betti.mem_potSub
attribute [local simp] GlobalTheory.KZ.Betti.mem_trivSub



set_option autoImplicit false
open GlobalTheory.KZ GlobalTheory.KZ.H3 Matrix
open scoped MatrixGroups TensorProduct
open GlobalTheory GlobalTheory.KZ GlobalTheory.KZ.SlPLaws
open MvPolynomial
variable {R : Type} [CommRing R]
namespace GlobalTheory.KZ.SlPLaws
theorem _root_.solution (w : ℕ) (p : MvPolynomial (Fin 2) R) (hp : p.IsHomogeneous w) :
    slP (-1) p = (-1 : R) ^ w • p := by
  have e : (slP (R := R) (-1)) = aeval fun i => (-1 : R) • X i := by
    apply MvPolynomial.algHom_ext
    intro i
    fin_cases i <;> simp [slP_X]
  rw [e]
  conv_lhs => rw [p.as_sum]
  conv_rhs => rw [p.as_sum]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun v hv => ?_
  have hw := hp (mem_support_iff.mp hv)
  rw [aeval_monomial]
  simp only [smul_pow, Finsupp.prod_pow]
  have hw' : v 0 + v 1 = w := by
    rw [← hw, Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_two]; simp
  rw [Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, monomial_eq,
    Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two, ← hw']
  simp only [smul_eq_C_mul, algebraMap_eq, pow_add, map_mul, map_pow, map_neg, map_one]
  ring
end GlobalTheory.KZ.SlPLaws
