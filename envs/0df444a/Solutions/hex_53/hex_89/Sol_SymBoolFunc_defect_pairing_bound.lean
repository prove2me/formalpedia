-- Prove2me | solution 1 for SymBoolFunc.defect_pairing_bound
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:54:39.211864+00:00
-- url     : https://prove2.me/submissions/4deb95a8-d7d4-4322-80a8-afa4957136a0

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_42.hex_d2.Def_SymBoolFunc_Cube
import Definitions.hex_87.hex_21.Def_SymBoolFunc_Multilinear
import Definitions.hex_38.hex_90.Def_SymBoolFunc_Degree
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_b0.hex_d4.Def_SymBoolFunc_DegreeMoments
import Definitions.hex_8b.hex_f0.Def_SymBoolFunc_BinomialTilt
import Definitions.hex_18.hex_a6.Def_SymBoolFunc_BinomialWeights
import Definitions.hex_71.hex_b6.Def_SymBoolFunc_Coordinates
import Definitions.hex_98.hex_4c.Def_SymBoolFunc_StandingParameters
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_97.hex_af.Def_SymBoolFunc_SequencePolynomial
import Definitions.hex_34.hex_21.Def_SymBoolFunc_MinimalPolynomial
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_f5.hex_8c.Def_SymBoolFunc_FlatWindow
import Definitions.hex_4d.hex_bd.Def_SymBoolFunc_FlatteningPolynomial
import Definitions.hex_ea.hex_38.Def_SymBoolFunc_DeterminantSize
import Definitions.hex_e5.hex_2c.Def_SymBoolFunc_AsymptoticParameters
import Definitions.hex_f9.hex_b9.Def_SymBoolFunc_CentralRationalStructure
import Definitions.hex_f8.hex_c3.Def_SymBoolFunc_CentralRecurrenceTheorem
import Definitions.hex_ca.hex_9d.Def_SymBoolFunc_AgreementInterval
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_ab.hex_57.Def_SymBoolFunc_ConfluentProducts
import Definitions.hex_f7.hex_3d.Def_SymBoolFunc_CyclotomicFactorization
import Definitions.hex_aa.hex_09.Def_SymBoolFunc_PadicBounds
import Definitions.hex_e6.hex_69.Def_SymBoolFunc_RecurrenceArithmetic
import Definitions.hex_09.hex_6a.Def_SymBoolFunc_AngularCount
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Definitions.hex_4f.hex_ec.Def_SymBoolFunc_Prediction
import Definitions.hex_65.hex_ad.Def_SymBoolFunc_RationalFilter
import Definitions.hex_e5.hex_8c.Def_SymBoolFunc_Separation
import Definitions.hex_8e.hex_e9.Def_SymBoolFunc_Heights
import Definitions.hex_f3.hex_33.Def_SymBoolFunc_CircleWeights
import Definitions.hex_0b.hex_01.Def_SymBoolFunc_ContourIdentity
import Definitions.hex_d4.hex_6e.Def_SymBoolFunc_AveragedRays
import Definitions.hex_c4.hex_04.Def_SymBoolFunc_AnnihilatorApprox
import Definitions.hex_b2.hex_1e.Def_SymBoolFunc_FarSector
import Definitions.hex_ae.hex_18.Def_SymBoolFunc_ElementaryEndpointTest
import Definitions.hex_4f.hex_90.Def_SymBoolFunc_EndpointComparison
import Definitions.hex_6c.hex_28.Def_SymBoolFunc_RectangleResidues
import Definitions.hex_b1.hex_b1.Def_SymBoolFunc_RootCountPairing
import Theorems.hex_43.hex_1b.Thm_SymBoolFunc_far_end_sum_bound
import Theorems.hex_c0.hex_ff.Thm_SymBoolFunc_monotone_weight
import Theorems.hex_51.hex_98.Thm_SymBoolFunc_saddle_point_bounds

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

end

section

namespace SymBoolFunc

open Polynomial Finset

/-- Lemma `lem:binomial-transform`(b): `S_f(z) = (1-z)^n (B f)(x(z))` for `z ≠ 1`. -/
theorem testGF_eval {n : ℕ} (hn : 0 < n) (f : ℂ[X]) {z : ℂ} (hz : z ≠ 1) :
    (testGF n f).eval z = (1 - z) ^ n * (binTransform n f).eval (xCoord n z) := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hz' : (1 : ℂ) - z ≠ 0 := sub_ne_zero.mpr (Ne.symm hz)
  have h1 : 1 / (2 * n : ℂ) * (n - xCoord n z) = -z / (1 - z) := by
    unfold xCoord; field_simp; ring
  have h2 : 1 / (2 * n : ℂ) * (n + xCoord n z) = 1 / (1 - z) := by
    unfold xCoord; field_simp; ring
  simp only [testGF, binTransform, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, eval_sub,
    eval_add, h1, h2, mul_sum]
  apply sum_congr rfl
  intro k hk
  have hk' : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
  have hsplit : (1 - z) ^ n = (1 - z) ^ k * (1 - z) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hk']
  rw [hsplit, div_pow, div_pow, one_pow]
  field_simp
  rw [neg_pow]
  ring

theorem coeff_testGF (n : ℕ) (f : ℂ[X]) (k : ℕ) :
    (testGF n f).coeff k =
      if k ≤ n then (-1 : ℂ) ^ k * (n.choose k : ℂ) * f.eval ((n : ℂ) - 2 * k) else 0 := by
  rw [testGF, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  simp [mem_range]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Metric Finset

noncomputable def analyticTaylorCoeff (f : ℂ → ℂ) (j : ℕ) : ℂ :=
  iteratedDeriv j f 0 / (j.factorial : ℂ)

theorem norm_analyticTaylorCoeff_le_radius {f : ℂ → ℂ} {r A : ℝ} (hr : 0 < r)
    (hf : DiffContOnCl ℂ f (ball 0 r)) (hbound : ∀ z ∈ sphere 0 r, ‖f z‖ ≤ A)
    (j : ℕ) : ‖analyticTaylorCoeff f j‖ ≤ A / r ^ j := by
  have he := Complex.norm_iteratedDeriv_le_of_forall_mem_sphere_norm_le j hr hf hbound
  rw [analyticTaylorCoeff, norm_div, Complex.norm_natCast]
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Nat.factorial_pos j))).mpr
  convert he using 1
  all_goals first | rfl | ring

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Matrix Finset

variable {K : Type*} [Field K]

/-- Taylor coefficients are the usual derivatives divided by the factorial. -/
theorem taylor_coeff_eq_derivative_div {K : Type*} [Field K] [CharZero K]
    (a : K) (m : ℕ) (P : K[X]) :
    (taylor a P).coeff m = ((derivative^[m]) P).eval a / (m.factorial : K) := by
  have h := congrArg (fun Q : K[X] ↦ Q.eval a)
    (congrFun (factorial_smul_hasseDeriv (R := K) (k := m)) P)
  change (m.factorial • hasseDeriv m P).eval a = ((derivative^[m]) P).eval a at h
  rw [eval_smul, nsmul_eq_mul] at h
  rw [taylor_coeff]
  apply (eq_div_iff (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m))).mpr
  simpa only [mul_comm] using h

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Metric

theorem polynomial_iteratedDeriv_eval (P : ℂ[X]) (j : ℕ) :
    iteratedDeriv j (fun z ↦ P.eval z) = fun z ↦ ((derivative^[j]) P).eval z := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [iteratedDeriv_succ, ih, Function.iterate_succ_apply']
    funext z
    exact Polynomial.deriv _

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Filter
open scoped Topology

theorem analyticTaylorCoeff_polynomial (P : ℂ[X]) (j : ℕ) :
    analyticTaylorCoeff (fun z ↦ P.eval z) j = P.coeff j := by
  rw [analyticTaylorCoeff, polynomial_iteratedDeriv_eval,
    ← taylor_coeff_eq_derivative_div]
  simp

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

/-- Cauchy's estimate for the coefficients of a polynomial on a circle. -/
theorem norm_coeff_le_of_circle (P : ℂ[X]) {ρ B : ℝ} (hρ : 0 < ρ)
    (h : ∀ z : ℂ, ‖z‖ = ρ → ‖P.eval z‖ ≤ B) (k : ℕ) : ‖P.coeff k‖ ≤ B / ρ ^ k := by
  have hc := norm_analyticTaylorCoeff_le_radius hρ P.differentiable.diffContOnCl
    (fun z hz ↦ h z (by simpa using hz)) k
  rwa [analyticTaylorCoeff_polynomial] at hc

/-- The coordinates of `-q_t` and `-1/q_t` are `u` and `-u`, as real numbers. -/
theorem xCoord_neg_qt {n t : ℕ} (ht : 1 ≤ t) (h2t : 2 * t < n) :
    xCoord n (-(((t : ℝ) / (n - t) : ℝ) : ℂ)) = (((n - 2 * t : ℕ) : ℝ) : ℂ) ∧
      xCoord n (-((((t : ℝ) / (n - t))⁻¹ : ℝ) : ℂ)) = -(((n - 2 * t : ℕ) : ℝ) : ℂ) := by
  obtain ⟨-, -, h3, h4⟩ := saddle_point_bounds ht h2t
  have e : ((((t : ℝ) / (n - t) : ℝ) : ℂ)) = (t : ℂ) / (n - t) := by push_cast; ring
  refine ⟨?_, ?_⟩
  · rw [e, h3]; norm_cast
  · rw [Complex.ofReal_inv, e, h4]; norm_cast

theorem testPairing_eq_sum_coeff (n : ℕ) (f : ℂ[X]) (w : ℤ → ℂ) :
    testPairing n f w = ∑ k ∈ range (n + 1), (testGF n f).coeff k * w k := by
  rw [testPairing]; refine sum_congr rfl fun k hk ↦ ?_
  rw [coeff_testGF, ite_eq_left (Nat.lt_succ_iff.mp (mem_range.mp hk))]

/-- Step 2: summing the comparison coefficients against the defects. -/
theorem comparison_sum_bound {n t nb : ℕ} (ht : 1 ≤ t) (h2t : 2 * t < n) (htnb : t ≤ nb)
    {P : ℂ[X]} {E : ℤ → ℂ} {Φ : ℝ} (hΦ : 0 ≤ Φ)
    (hP : ∀ z : ℂ, ‖z‖ = (t : ℝ) / (n - t) →
      ‖P.eval z‖ ≤ (1 + (t : ℝ) / (n - t)) ^ n * Φ) :
    ‖∑ k ∈ range (nb + 1), P.coeff k * E k‖ ≤ (n + 1) * n.choose t * Φ *
      (∑ k ∈ range (t + 1), ((t : ℝ) / (n - t)) ^ (t - k) * ‖E k‖ +
        ∑ k ∈ Ioc t nb, ((t : ℝ) / (n - t))⁻¹ ^ (k - t) * ‖E k‖) := by
  set q : ℝ := (t : ℝ) / (n - t) with hq
  have htn : (t : ℝ) < n - t := by
    have : (2 * t : ℝ) < n := by exact_mod_cast h2t
    linarith
  have hq0 : 0 < q := div_pos (by exact_mod_cast ht) (by linarith)
  obtain ⟨hsad, -⟩ := saddle_point_bounds ht h2t
  rw [← hq] at hsad
  set B : ℝ := (n + 1) * n.choose t * Φ with hB
  have hB0 : 0 ≤ B := by positivity
  have hcoeff : ∀ k, ‖P.coeff k‖ ≤ B * q ^ t / q ^ k := by
    intro k
    refine (norm_coeff_le_of_circle P hq0 hP k).trans ?_
    rw [div_le_div_iff_of_pos_right (by positivity), hB]
    calc (1 + q) ^ n * Φ ≤ (n + 1) * n.choose t * q ^ t * Φ :=
          mul_le_mul_of_nonneg_right hsad hΦ
      _ = (n + 1) * n.choose t * Φ * q ^ t := by ring
  rw [← sum_range_add_sum_Ico _ (show t + 1 ≤ nb + 1 by omega), mul_add]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
    have hk : k ≤ t := Nat.lt_succ_iff.mp (mem_range.mp hk)
    rw [norm_mul]
    have : B * q ^ t / q ^ k = B * q ^ (t - k) := by
      rw [show t = (t - k) + k by omega, pow_add, show t - k + k - k = t - k by omega]
      field_simp
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hcoeff k).trans this.le) (norm_nonneg _)
  · rw [show Ico (t + 1) (nb + 1) = Ioc t nb by ext; simp only [mem_Ico, mem_Ioc]; omega,
      mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
    have hk : t < k := (mem_Ioc.mp hk).1
    rw [norm_mul]
    have : B * q ^ t / q ^ k = B * q⁻¹ ^ (k - t) := by
      rw [show k = (k - t) + t by omega, pow_add, show k - t + t - t = k - t by omega, inv_pow]
      field_simp
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right ((hcoeff k).trans this.le) (norm_nonneg _)

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C}
  {η : ℝ}

end SymBoolFunc

end

section

namespace SymBoolFunc

open Filter Polynomial Finset

variable {Λs : ℝ} {n : ℕ} {S : Standing Λs n} {C : CentralData S} {W : WorkingBlock C} {η : ℝ}

/-- Step 4 of Lemma `lem:root-count`: the defect pairing (equation `eq:inner-defect-bound`, before
the binomial factor bound). -/
theorem defect_pairing_bound__sol (W : WorkingBlock C) {E : ℤ → ℂ} {f : ℂ[X]} {D : ℕ}
    {x₀ Γ H₀ : ℝ} (ht1 : 1 ≤ W.t) (hfdeg : (binTransform n f).natDegree ≤ D) (hx₀ : 0 < x₀)
    (hx₀n : x₀ ≤ n) (hD : (D : ℝ) ≤ x₀ ^ 2 / (2 * n))
    (hΓ : ∀ x : ℂ, ‖x‖ ≤ x₀ → ‖(binTransform n f).eval x‖ ≤ Γ)
    (hd1 : ∑ k ∈ range (W.t + 1), W.qt ^ (W.t - k) * ‖E k‖ ≤ Real.exp H₀ / W.kappa)
    (hd2 : ∑ k ∈ Icc (n - W.t) n, W.qt ^ (k - (n - W.t)) * ‖E k‖ ≤ Real.exp H₀ / W.kappa)
    (hd3 : ∑ k ∈ Ioo W.t (n - W.t), W.qt⁻¹ ^ (n - W.t - k) * ‖E k‖ ≤ Real.exp H₀ / W.kappa) :
    ‖testPairing n f E‖ ≤ 3 * ((n + 1) * n.choose W.t *
      (Γ * max 1 (((n - 2 * W.t : ℕ) : ℝ) / x₀) ^ D)) * (Real.exp H₀ / W.kappa) := by
  have h2t := W.two_t_lt
  have hn : 0 < n := by omega
  have htn : (W.t : ℝ) < n - W.t := by
    have : (2 * W.t : ℝ) < n := by exact_mod_cast h2t
    linarith
  set q : ℝ := (W.t : ℝ) / (n - W.t) with hq
  have hq0 : 0 < q := div_pos (by exact_mod_cast ht1) (by linarith)
  have hq1 : q < 1 := (div_lt_one (by linarith)).mpr htn
  set u : ℝ := ((n - 2 * W.t : ℕ) : ℝ) with hu
  have hu0 : 0 ≤ u := Nat.cast_nonneg _
  set Φ : ℝ := Γ * max 1 (u / x₀) ^ D with hΦ
  have hΓ0 : 0 ≤ Γ := (norm_nonneg _).trans (hΓ 0 (by simpa using hx₀.le))
  have hΦ0 : 0 ≤ Φ := by positivity
  obtain ⟨-, -, hmw⟩ := monotone_weight hn (binTransform n f) hfdeg hx₀ hx₀n hD hΓ
  obtain ⟨hxq, hxq'⟩ := xCoord_neg_qt ht1 h2t
  rw [← hq, ← hu] at hxq hxq'
  have hP1 : ∀ z : ℂ, ‖z‖ = q → ‖(testGF n f).eval z‖ ≤ (1 + q) ^ n * Φ := by
    intro z hz
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; linarith
    rw [testGF_eval hn f hz1]
    refine (hmw q hq0 hq1.ne z hz).trans (le_of_eq ?_)
    rw [hxq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0, hΦ]; ring
  have hP2 : ∀ z : ℂ, ‖z‖ = q⁻¹ → ‖(testGF n f).eval z‖ ≤ (1 + q⁻¹) ^ n * Φ := by
    intro z hz
    have hρ1 : 1 < q⁻¹ := (one_lt_inv₀ hq0).mpr hq1
    have hz1 : z ≠ 1 := fun h ↦ by rw [h, norm_one] at hz; linarith
    rw [testGF_eval hn f hz1]
    refine (hmw q⁻¹ (inv_pos.mpr hq0) hρ1.ne' z hz).trans (le_of_eq ?_)
    rw [show ((q⁻¹ : ℝ) : ℂ) = (((W.t : ℝ) / (n - W.t))⁻¹ : ℝ) by rw [hq]] at *
    rw [hxq', norm_neg, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hu0, hΦ]; ring
  have hS1 := comparison_sum_bound (n := n) (nb := W.t) (E := E) ht1 h2t le_rfl hΦ0 hP1
  have hS2 := far_end_sum_bound (n := n) (nb := W.t) (E := E) ht1 h2t le_rfl hΦ0 hP2
  rw [Ioc_self, sum_empty, add_zero] at hS1
  rw [testPairing_eq_sum_coeff, ← sum_range_add_sum_Ico _ (show W.t + 1 ≤ n + 1 by omega)]
  have hB0 : 0 ≤ (n + 1 : ℝ) * n.choose W.t * Φ := by positivity
  calc ‖∑ k ∈ range (W.t + 1), (testGF n f).coeff k * E k +
        ∑ k ∈ Ico (W.t + 1) (n + 1), (testGF n f).coeff k * E k‖
      ≤ (n + 1) * n.choose W.t * Φ * (∑ k ∈ range (W.t + 1), q ^ (W.t - k) * ‖E k‖) +
        (n + 1) * n.choose W.t * Φ * (∑ k ∈ Icc (n - W.t) n, q ^ (k - (n - W.t)) * ‖E k‖ +
          ∑ k ∈ Ioo W.t (n - W.t), q⁻¹ ^ (n - W.t - k) * ‖E k‖) :=
        (norm_add_le _ _).trans (add_le_add hS1 hS2)
    _ ≤ (n + 1) * n.choose W.t * Φ * (Real.exp H₀ / W.kappa) +
        (n + 1) * n.choose W.t * Φ * (Real.exp H₀ / W.kappa + Real.exp H₀ / W.kappa) := by
        gcongr
        exacts [hd1, hd2, hd3]
    _ = _ := by ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.defect_pairing_bound__sol := @SymBoolFunc.defect_pairing_bound__sol
