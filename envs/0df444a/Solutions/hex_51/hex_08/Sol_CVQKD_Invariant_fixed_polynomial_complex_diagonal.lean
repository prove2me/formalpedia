-- Prove2me | solution 1 for CVQKD.Invariant.fixed_polynomial_complex_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:45.724571+00:00
-- url     : https://prove2.me/submissions/e00c956e-03cc-4b58-82e5-5a07ad1628f4

import Definitions.hex_4a.hex_5a.Def_CVQKD_Fock_FiniteCoherent
import Definitions.hex_76.hex_de.Def_CVQKD_Fock_Gram
import Definitions.hex_0d.hex_4b.Def_CVQKD_Fock_Occupation
import Definitions.hex_be.hex_16.Def_CVQKD_Invariant_Definitions
import Definitions.hex_0e.hex_04.Def_CVQKD_Invariant_DiagonalWeights
import Definitions.hex_1b.hex_ee.Def_CVQKD_Invariant_PassiveAction
import Definitions.hex_63.hex_ab.Def_CVQKD_Invariant_PhotonSectors
import Definitions.hex_86.hex_e7.Def_CVQKD_Resolution_KernelFourier

noncomputable section

section
set_option backward.isDefEq.respectTransparency false

open scoped BigOperators ComplexConjugate Classical
namespace CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

omit [DecidableEq M] in
private theorem variableScaling_monomial (a : M → ℂ) (d : Occupation M) (b : ℂ) :
    variableScaling a (monomial d b) = (∏ i, a i ^ d i) • monomial d b := by
  simp only [variableScaling, aeval_monomial]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp only [smul_pow, Finset.prod_smul, mul_smul_comm]
  congr 1
  rw [monomial_eq, Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  rfl

private theorem coeff_variableScaling (a : M → ℂ) (p : MvPolynomial M ℂ) (d : Occupation M) :
    coeff d (variableScaling a p) = (∏ i, a i ^ d i) * coeff d p := by
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp only [map_add, coeff_add, hp, hq, mul_add]
  | monomial e b =>
    rw [variableScaling_monomial, coeff_smul]
    by_cases h : e = d
    · subst e; rfl
    · simp [coeff_monomial, h]

private theorem rowPhase_substitution (n : ℕ) (r : Fin n) (z : ℂ) (hz : ‖z‖ = 1) :
    linearSubstitution (passiveMatrix n (rowPhase n r z hz)) =
      variableScaling (Sum.elim (fun si => if si.1 = r then z else 1)
        (fun sj => if sj.1 = r then conj z else 1)) := by
  ext m : 1
  cases m with
  | inl si =>
    rw [passiveSubstitution_c]
    simp +contextual [rowPhase, Matrix.diagonal_apply, variableScaling, ite_smul, apply_ite]
  | inr sj =>
    rw [passiveSubstitution_d]
    simp +contextual [rowPhase, Matrix.diagonal_apply, variableScaling, ite_smul, apply_ite]

private theorem rowPhase_coefficient (n : ℕ) (r : Fin n) (z : ℂ) (hz : ‖z‖ = 1)
    (p : MvPolynomial (PhysicalModes n) ℂ) (d : Occupation (PhysicalModes n)) :
    coeff d (linearSubstitution (passiveMatrix n (rowPhase n r z hz)) p) =
      (conj z ^ dDegree n d r * z ^ cDegree n d r) * coeff d p := by
  rw [rowPhase_substitution, coeff_variableScaling]
  simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.elim_inl, Sum.elim_inr]
  have hc : (∏ s : Fin n, ∏ i : Fin 2, (if s = r then z else 1) ^ d (Sum.inl (s,i))) =
      z ^ cDegree n d r := by
    simp only [ite_pow, one_pow, Finset.prod_ite_irrel, Finset.prod_const_one]
    simp [cDegree, Finset.prod_pow_eq_pow_sum]
  have hd' : (∏ s : Fin n, ∏ j : Fin 2,
      (if s = r then conj z else 1) ^ d (Sum.inr (s,j))) = conj z ^ dDegree n d r := by
    simp only [ite_pow, one_pow, Finset.prod_ite_irrel, Finset.prod_const_one]
    simp [dDegree, Finset.prod_pow_eq_pow_sum]
  rw [hc, hd', mul_comm (z ^ cDegree n d r)]

/-- Full U(n) invariance forces equality of c and d occupation counts at every site. -/
private theorem fixed_polynomial_row_balance (n : ℕ) (p : MvPolynomial (PhysicalModes n) ℂ)
    (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p)
    (d : Occupation (PhysicalModes n)) (hd : coeff d p ≠ 0) (r : Fin n) :
    cDegree n d r = dDegree n d r := by
  by_contra hne
  have hi (z : ℂ) (hz : ‖z‖ = 1) :
      (conj z ^ dDegree n d r * z ^ cDegree n d r) * coeff d p = coeff d p := by
    rw [← rowPhase_coefficient n r z hz, hp]
  have hav : Real.circleAverage
      (fun z : ℂ => conj z ^ dDegree n d r * z ^ cDegree n d r * coeff d p) 0 1 =
      coeff d p := by
    calc
      _ = Real.circleAverage (fun _ : ℂ => coeff d p) 0 1 := by
        apply Real.circleAverage_congr_sphere
        intro z hz
        exact hi z (by simpa only [Metric.mem_sphere, dist_zero_right, abs_one] using hz)
      _ = coeff d p := Real.circleAverage_const _ 0 1
  have hmul : Real.circleAverage
      (fun z : ℂ => conj z ^ dDegree n d r * z ^ cDegree n d r * coeff d p) 0 1 = 0 := by
    have heq : Real.circleAverage
        (fun z : ℂ => conj z ^ dDegree n d r * z ^ cDegree n d r * coeff d p) 0 1 =
        Real.circleAverage (fun z : ℂ => conj z ^ dDegree n d r * z ^ cDegree n d r) 0 1 *
          coeff d p := by
      simp only [Real.circleAverage_def, intervalIntegral.integral_mul_const, smul_mul_assoc]
    rw [heq, circleAverage_conj_pow_mul_pow, if_neg (Ne.symm hne), zero_mul]
  exact hd (hav.symm.trans hmul)
end CVQKD.Invariant
end

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexConjugate Classical
open CVQKD
open CVQKD.Invariant
open CVQKD.Fock CVQKD.Resolution MvPolynomial
variable {M : Type*} [Fintype M] [DecidableEq M]

theorem solution (n : ℕ) (p : MvPolynomial (PhysicalModes n) ℂ)
    (hp : ∀ U : ModeUnitary n, linearSubstitution (passiveMatrix n U) p = p)
    (z : Fin n → ℂ) (hz : ∀ r, z r ≠ 0) :
    variableScaling (Sum.elim (fun ri => z ri.1) (fun rj => (z rj.1)⁻¹)) p = p := by
  ext d
  rw [coeff_variableScaling]
  by_cases hd : coeff d p = 0
  · simp [hd]
  · have hb := fixed_polynomial_row_balance n p hp d hd
    have hprod : (∏ m : PhysicalModes n,
        (Sum.elim (fun ri => z ri.1) (fun rj => (z rj.1)⁻¹) m) ^ d m) = 1 := by
      simp only [Fintype.prod_sum_type, Fintype.prod_prod_type, Sum.elim_inl, Sum.elim_inr,
        Finset.prod_pow_eq_pow_sum]
      change (∏ r, z r ^ cDegree n d r) * (∏ r, (z r)⁻¹ ^ dDegree n d r) = 1
      rw [← Finset.prod_mul_distrib]
      apply Finset.prod_eq_one
      intro r _
      rw [hb r, inv_pow, mul_inv_cancel₀ (pow_ne_zero _ (hz r))]
    rw [hprod, one_mul]
