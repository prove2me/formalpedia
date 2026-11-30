-- Prove2me | solution 1 for Nikodym.LowerBound.isHomogeneous_of_forall_scaleEquiv_eq
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T01:32:25.102144+00:00
-- url     : https://prove2.me/submissions/47890576-6fa0-414b-b149-96935eb567ac

import Definitions.hex_a7.hex_2a.Def_Nikodym_LowerBound_Algebra_NormalizationSetting
import Definitions.hex_1b.hex_d4.Def_Nikodym_LowerBound_Algebra_GradedNorm
import Theorems.hex_3b.hex_7b.Thm_Nikodym_LowerBound_LineIn_mono
import Theorems.hex_cb.hex_9d.Thm_Nikodym_LowerBound_liftPt_apply
import Theorems.hex_10.hex_9f.Thm_Nikodym_LowerBound_liftPt_zero
import Theorems.hex_ce.hex_66.Thm_Nikodym_LowerBound_lineQuotEquiv_mk
attribute [local simp] Nikodym.LowerBound.liftPt_apply
attribute [local simp] Nikodym.LowerBound.liftPt_zero
attribute [local simp] Nikodym.LowerBound.lineQuotEquiv_mk



set_option autoImplicit true
open Nikodym Nikodym.LowerBound
open MvPolynomial
attribute [local instance] MvPolynomial.gradedAlgebra
variable {K : Type*} [Field K] {σ : Type*}
namespace Nikodym.LowerBound
theorem _root_.solution [Infinite K] {F : MvPolynomial σ K} {e : ℕ}
    (h : ∀ u : Kˣ, scaleEquiv u F = C ((u : K) ^ e) * F) : F.IsHomogeneous e := by
  intro α hα
  suffices key : α.degree = e by
    rw [Finsupp.degree_eq_weight_one] at key
    exact key
  by_contra hne
  have hcoeff : ∀ u : Kˣ, (u : K) ^ α.degree = (u : K) ^ e := fun u ↦ by
    have := congrArg (coeff α) (h u)
    rw [coeff_scaleEquiv, coeff_C_mul] at this
    exact mul_right_cancel₀ hα this
  set p : Polynomial K := Polynomial.X ^ α.degree - Polynomial.X ^ e with hp
  have hp0 : p ≠ 0 := fun h0 ↦ by
    have := congrArg (Polynomial.coeff · α.degree) h0
    simp only [hp, Polynomial.coeff_sub, Polynomial.coeff_X_pow, if_true, Polynomial.coeff_zero,
      if_neg hne, sub_zero] at this
    exact one_ne_zero this
  refine hp0 (Polynomial.eq_zero_of_infinite_isRoot p ?_)
  refine Set.Infinite.mono ?_ ((Set.finite_singleton (0 : K)).infinite_compl)
  intro x hx
  have hx0 : x ≠ 0 := hx
  simp only [Set.mem_setOf_eq, hp, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_pow,
    Polynomial.eval_X]
  have hx' := hcoeff (Units.mk0 x hx0)
  rw [Units.val_mk0] at hx'
  rw [hx', sub_self]
end Nikodym.LowerBound
