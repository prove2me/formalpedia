-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AI.I1.chartRho_chartIdeal
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T12:56:06.667084+00:00
-- url     : https://prove2.me/submissions/3fa66438-c4c9-4279-b73b-32a2c8fe6584

import Definitions.hex_fa.hex_43.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_MemDivSuppOfDivCycleNeZero
import Definitions.hex_56.hex_20.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_ExistsMonomialNotMem
import Definitions.hex_c1.hex_d4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArithmeticIntersection_MultihomogeneousIdeals_CurvePt
import Theorems.hex_71.hex_2c.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_mem_weighted_of_isMultiHomog
import Theorems.hex_2c.hex_2e.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_chartTheta_eq_zero_iff
import Theorems.hex_0d.hex_b7.Thm_ReciprocityTheory_ChartRestriction_G_AI_I1_chartTheta_X_ne_zero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
noncomputable section
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
section Weight
variable [DecidableEq K]
attribute [local instance] MvPolynomial.weightedGradedAlgebra
end Weight
section Rho
variable {W : Ideal (MRingOver F ι)} [hWp : W.IsPrime]
private theorem aeval_mul_const_of_isMultiHomog {A : Type*} [CommRing A] [Algebra F A] (c : K → A)
    (y : (Σ k, ι k) → A) {f : MRingOver F ι} {a : K → ℕ} (hf : IsMultiHomog f a) :
    aeval (fun p => c p.1 * y p) f = (∏ k, c k ^ a k) * aeval y f := by
  classical
  conv_lhs => rw [MvPolynomial.as_sum f]
  conv_rhs => rw [MvPolynomial.as_sum f]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hw := (mem_weightedHomogeneousSubmodule _ _ _ _).mp (mem_weighted_of_isMultiHomog hf)
    (MvPolynomial.mem_support_iff.mp hm)
  rw [weight_mw] at hw
  rw [aeval_monomial, aeval_monomial]
  have key : (m.prod fun p e => c p.1 ^ e) = ∏ k, c k ^ a k := by
    rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _), Fintype.prod_sigma, ← hw]
    simp only [Finset.prod_pow_eq_pow_sum]
  have split : (m.prod fun p e => (c p.1 * y p) ^ e) =
      (m.prod fun p e => c p.1 ^ e) * m.prod fun p e => y p ^ e := by
    simp only [mul_pow]
    exact Finsupp.prod_mul
  rw [split, key]
  ring
end Rho
section Point
variable {W : Ideal (MRingOver F ι)}
end Point
end ReciprocityTheory.ChartRestriction.G.AI.I1
end
end

set_option autoImplicit false
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AI ReciprocityTheory.ChartRestriction.G.AI.I1
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo
variable {K : Type*} [Fintype K] {ι : K → Type*} [∀ k, Fintype (ι k)] {F : Type*} [Field F]
variable {W : Ideal (MRingOver F ι)} [hWp : W.IsPrime]
namespace ReciprocityTheory.ChartRestriction.G.AI.I1
theorem _root_.solution (hW : IsMultiHomogIdeal W) {j : ∀ k, ι k} (hj : IsChart W j)
    {g : MRingOver F ι} (hg : g ∈ chartIdeal W j) : chartRho W j g = 0 := by
  have hX : ∀ k, chartRho W j (X ⟨k, j k⟩ - 1) = 0 := by
    intro k
    rw [map_sub, map_one]
    unfold chartRho chartC
    rw [aeval_X, inv_mul_cancel₀ (chartTheta_X_ne_zero hj k), sub_self]
  obtain ⟨S, hS, hWS⟩ := hW
  have hS0 : Ideal.span S ≤ RingHom.ker (chartRho W j) := by
    rw [Ideal.span_le]
    intro f hf
    obtain ⟨a, ha⟩ := hS f hf
    have hfW : f ∈ W := by
      rw [hWS]
      exact Ideal.subset_span hf
    rw [SetLike.mem_coe, RingHom.mem_ker]
    have h1 := aeval_mul_const_of_isMultiHomog (chartC W j) (fun p => chartTheta W (X p)) ha
    have h2 : aeval (fun p => chartTheta W (X p)) f = chartTheta W f :=
      (DFunLike.congr_fun (MvPolynomial.aeval_unique (chartTheta W)) f).symm
    have h3 : chartRho W j f = (∏ k, chartC W j k ^ a k) * chartTheta W f := by
      rw [← h2, ← h1]
      rfl
    rw [h3, chartTheta_eq_zero_iff.mpr hfW, mul_zero]
  have hker : chartIdeal W j ≤ RingHom.ker (chartRho W j) := by
    unfold chartIdeal
    refine sup_le (hWS.le.trans hS0) ?_
    rw [Ideal.span_le]
    rintro _ ⟨k, rfl⟩
    exact RingHom.mem_ker.mpr (hX k)
  exact RingHom.mem_ker.mp (hker hg)
end ReciprocityTheory.ChartRestriction.G.AI.I1
