-- Prove2me | solution 1 for GlobalTheory.Harm.colSubst_isWeightedHomogeneous
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T21:24:48.985154+00:00
-- url     : https://prove2.me/submissions/be8ed629-3e1b-4aa8-bbe7-28fd2aa8ae3c

import Mathlib
import Definitions.hex_8e.hex_e5.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsWeightedHomogeneousOfMemOrbitSpan
import Theorems.hex_c7.hex_01.Thm_GlobalTheory_Harm_rowForm_isWeightedHomogeneous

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
variable {R S : Type*} [CommRing R] [CommRing S] {T : Type*} {p q n : ℕ} {κ κ' κ'' : Type*}
variable [Fintype κ] [Fintype κ'] [Fintype κ'']
omit [Fintype κ]
namespace GlobalTheory.Harm
theorem _root_.solution {M : Type*} [AddCommMonoid M] (w : T → Fin p ⊕ Fin q → M)
    (A : T → Matrix κ κ' R) (B : T → Matrix κ' κ R) {P : Poly R T p q κ} {m : M}
    (hP : IsWeightedHomogeneous (rowWeight w) P m) :
    IsWeightedHomogeneous (rowWeight w) (colSubst A B P) m := by
  rw [P.as_sum, map_sum]
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [← hP (mem_support_iff.mp hd), colSubst, aeval_monomial, Finsupp.weight_apply, Finsupp.sum,
    Finsupp.prod]
  refine IsWeightedHomogeneous.C_mul ?_ _
  refine IsWeightedHomogeneous.prod _ _ _ fun v _ => IsWeightedHomogeneous.pow ?_ _
  obtain ⟨t, a | b, k⟩ := v
  · exact rowForm_isWeightedHomogeneous w t _ _
  · exact rowForm_isWeightedHomogeneous w t _ _
end GlobalTheory.Harm
