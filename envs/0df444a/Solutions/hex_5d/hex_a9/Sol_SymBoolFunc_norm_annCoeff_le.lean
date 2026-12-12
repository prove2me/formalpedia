-- Prove2me | solution 1 for SymBoolFunc.norm_annCoeff_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:49:07.468389+00:00
-- url     : https://prove2.me/submissions/c2742fc4-8f6b-4b78-a85a-bc02a0195e21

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

open Polynomial Finset

theorem coeffL1Norm_nonneg (P : ℂ[X]) : 0 ≤ coeffL1Norm P :=
  sum_nonneg (fun _ _ ↦ norm_nonneg _)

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

theorem analyticTaylorCoeff_congr {f g : ℂ → ℂ} (hfg : f =ᶠ[𝓝 0] g) (j : ℕ) :
    analyticTaylorCoeff f j = analyticTaylorCoeff g j := by
  rw [analyticTaylorCoeff, analyticTaylorCoeff, hfg.iteratedDeriv_eq]

theorem analyticTaylorCoeff_mul {f g : ℂ → ℂ} (hf : AnalyticAt ℂ f 0)
    (hg : AnalyticAt ℂ g 0) (j : ℕ) :
    analyticTaylorCoeff (fun z ↦ f z * g z) j =
      ∑ i ∈ range (j + 1), analyticTaylorCoeff f i * analyticTaylorCoeff g (j - i) := by
  rw [analyticTaylorCoeff, iteratedDeriv_fun_mul hf.contDiffAt hg.contDiffAt, sum_div]
  apply sum_congr rfl
  intro i hi
  have hij : i ≤ j := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [Nat.cast_choose ℂ hij, analyticTaylorCoeff, analyticTaylorCoeff]
  have hfac (k : ℕ) : (k.factorial : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  field_simp [hfac]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset
open scoped ComplexConjugate

theorem rationalCoeff_convolution (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (m : ℕ) :
    ∑ i ∈ range (m + 1), D.coeff i * rationalCoeff N D (m - i) = N.coeff m := by
  have hD' : PowerSeries.constantCoeff (D : PowerSeries ℂ) ≠ 0 := by
    rwa [Polynomial.constantCoeff_coe]
  have h : (D : PowerSeries ℂ) * ((N : PowerSeries ℂ) * (D : PowerSeries ℂ)⁻¹) = N := by
    rw [mul_left_comm, PowerSeries.mul_inv_cancel _ hD', mul_one]
  have := congrArg (PowerSeries.coeff m) h
  rw [PowerSeries.coeff_mul, Polynomial.coeff_coe, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    at this
  simpa [rationalCoeff, Polynomial.coeff_coe] using this

/-- Two sequences with the same convolution against `D`, `D(0) ≠ 0`, are equal. -/
theorem eq_of_convolution_eq (D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (a b : ℕ → ℂ)
    (h : ∀ m, ∑ i ∈ range (m + 1), D.coeff i * a (m - i) =
      ∑ i ∈ range (m + 1), D.coeff i * b (m - i)) : a = b := by
  funext m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    have hm := h m
    rw [sum_range_succ', sum_range_succ'] at hm
    have hrest : ∑ i ∈ range m, D.coeff (i + 1) * a (m - (i + 1)) =
        ∑ i ∈ range m, D.coeff (i + 1) * b (m - (i + 1)) := by
      apply sum_congr rfl; intro i hi
      rw [ih (m - (i + 1)) (by have := mem_range.mp hi; omega)]
    rw [hrest, Nat.sub_zero] at hm
    have := add_left_cancel hm
    exact mul_left_cancel₀ hD this

theorem rationalCoeff_eq_analyticTaylorCoeff (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (j : ℕ) :
    rationalCoeff N D j = analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z) j := by
  have hD0 : D.eval 0 ≠ 0 := by rwa [← coeff_zero_eq_eval_zero]
  have hfan : AnalyticAt ℂ (fun z ↦ N.eval z / D.eval z) 0 :=
    (N.differentiable.analyticAt 0).div (D.differentiable.analyticAt 0) hD0
  have hconv : ∀ m, ∑ i ∈ range (m + 1), D.coeff i *
      analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z) (m - i) = N.coeff m := by
    intro m
    have hev : (fun z ↦ D.eval z * (N.eval z / D.eval z)) =ᶠ[nhds 0] fun z ↦ N.eval z := by
      have hc : ContinuousAt (fun z ↦ D.eval z) 0 := D.continuous.continuousAt
      filter_upwards [hc.eventually_ne hD0] with z hz
      field_simp
    have := analyticTaylorCoeff_mul (D.differentiable.analyticAt 0) hfan m
    rw [analyticTaylorCoeff_congr hev, analyticTaylorCoeff_polynomial] at this
    rw [this]
    apply sum_congr rfl; intro i _
    rw [analyticTaylorCoeff_polynomial]
  have := eq_of_convolution_eq D hD (rationalCoeff N D)
    (analyticTaylorCoeff (fun z ↦ N.eval z / D.eval z))
    (fun m ↦ by rw [rationalCoeff_convolution N D hD m, hconv m])
  exact congrFun this j

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem eval_normRootPoly (u : ℂ) (Z : Multiset ℂ) (x : ℂ) :
    (normRootPoly u Z).eval x = (Z.map fun ζ ↦ (x - ζ) / (u - ζ)).prod := by
  rw [normRootPoly, eval_multiset_prod, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun ζ _ ↦ ?_
  simp [div_eq_inv_mul]

theorem norm_eval_normRootPoly (u : ℂ) (Z : Multiset ℂ) (x : ℂ) :
    ‖(normRootPoly u Z).eval x‖ = (Z.map fun ζ ↦ ‖x - ζ‖ / ‖u - ζ‖).prod := by
  rw [eval_normRootPoly]
  induction Z using Multiset.induction with
  | empty => simp
  | cons a Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, norm_mul, ih,
      norm_div]

/-- Lower bound from factor bounds. -/
theorem le_norm_eval_normRootPoly {u : ℂ} {Z : Multiset ℂ} {x : ℂ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ ζ ∈ Z, c ≤ ‖x - ζ‖ / ‖u - ζ‖) :
    c ^ Multiset.card Z ≤ ‖(normRootPoly u Z).eval x‖ := by
  rw [norm_eval_normRootPoly]
  induction Z using Multiset.induction with
  | empty => simp
  | cons a Z ih =>
    rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ, mul_comm (c ^ _) c]
    exact mul_le_mul (h a (Multiset.mem_cons_self a Z))
      (ih fun ζ hζ ↦ h ζ (Multiset.mem_cons_of_mem hζ)) (pow_nonneg hc _)
      (hc.trans (h a (Multiset.mem_cons_self a Z)))

theorem norm_eval_le_coeffL1Norm_of_le (P : ℂ[X]) {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ‖P.eval z‖ ≤ coeffL1Norm P := by
  rw [eval_eq_sum]
  calc
    _ ≤ ∑ j ∈ P.support, ‖P.coeff j * z ^ j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ P.support, ‖P.coeff j‖ := sum_le_sum fun j _ ↦ by
        rw [norm_mul, norm_pow]
        exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
    _ = _ := rfl

theorem norm_lamCoord_le_one {n : ℕ} {x : ℂ} (hx : 0 ≤ x.re) : ‖lamCoord n x‖ ≤ 1 := by
  rw [lamCoord, norm_div]
  by_cases h0 : x + n = 0
  · rw [h0, norm_zero, div_zero]; norm_num
  rw [div_le_one (norm_pos_iff.mpr h0)]
  have h1 : ‖x - n‖ ^ 2 ≤ ‖x + n‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.add_re, Complex.natCast_re, Complex.sub_im,
      Complex.add_im, Complex.natCast_im, sub_zero, add_zero]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h1

theorem eval_lamPoly (A : ℂ[X]) (n : ℕ) {x : ℂ} (hx : x + n ≠ 0) :
    (lamPoly A n).eval x = A.eval (lamCoord n x) * (x + n) ^ A.natDegree := by
  rw [lamPoly, eval_finsetSum, eval_eq_sum_range, sum_mul]
  refine sum_congr rfl fun i hi ↦ ?_
  have hi' : i ≤ A.natDegree := Nat.lt_succ_iff.mp (mem_range.mp hi)
  simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, lamCoord]
  rw [div_pow, show A.natDegree = i + (A.natDegree - i) by omega, pow_add]
  rw [show i + (A.natDegree - i) - i = A.natDegree - i by omega]
  field_simp

theorem eval_annNum_div_annDen {A : ℂ[X]} {n : ℕ} {u : ℂ} {Z : Multiset ℂ} {w : ℂ}
    (hn : u + w + n ≠ 0) (hQ : (normRootPoly u Z).eval (u + w) ≠ 0) :
    (annNum A n u).eval w / (annDen A n u Z).eval w =
      A.eval (lamCoord n (u + w)) / (normRootPoly u Z).eval (u + w) := by
  simp only [annNum, annDen, eval_comp, eval_add, eval_X, eval_C, eval_mul, eval_pow]
  rw [add_comm w u, eval_lamPoly A n hn]
  have : (u + w + n) ^ A.natDegree ≠ 0 := pow_ne_zero _ hn
  field_simp

section Bounds

variable {A : ℂ[X]} {n : ℕ} {u : ℝ} {Z : Multiset ℂ}

theorem factor_lower {ζ w : ℂ} {u : ℝ} (hu : 0 < u) (hζ : 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖) :
    1 - ‖w‖ / (7 / 8 * u) ≤ ‖(u : ℂ) + w - ζ‖ / ‖(u : ℂ) - ζ‖ := by
  have hpos : 0 < ‖(u : ℂ) - ζ‖ := lt_of_lt_of_le (by positivity) hζ
  have h1 : ‖(u : ℂ) - ζ‖ - ‖w‖ ≤ ‖(u : ℂ) + w - ζ‖ := by
    have := norm_sub_norm_le ((u : ℂ) - ζ) (-w)
    rw [sub_neg_eq_add, norm_neg, show (u : ℂ) - ζ + w = u + w - ζ by ring] at this
    linarith
  have h2 : ‖w‖ / ‖(u : ℂ) - ζ‖ ≤ ‖w‖ / (7 / 8 * u) :=
    div_le_div_of_nonneg_left (norm_nonneg _) (by positivity) hζ
  rw [le_div_iff₀ hpos]
  have : ‖w‖ / ‖(u : ℂ) - ζ‖ * ‖(u : ℂ) - ζ‖ = ‖w‖ := div_mul_cancel₀ _ hpos.ne'
  nlinarith

theorem annDen_eval_ne (hu : 0 < u) (hZ : ∀ ζ ∈ Z, 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖) {w : ℂ}
    (hw : ‖w‖ < 7 / 8 * u) : (annDen A n u Z).eval w ≠ 0 := by
  have hn : (u : ℂ) + w + n ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at this
    have := Complex.abs_re_le_norm w
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith [abs_le.mp ‹|w.re| ≤ ‖w‖›]
  have hQ : (normRootPoly u Z).eval (u + w) ≠ 0 := by
    have hc : 0 < 1 - ‖w‖ / (7 / 8 * u) := by
      rw [sub_pos, div_lt_one (by positivity)]; exact hw
    have := le_norm_eval_normRootPoly hc.le (fun ζ hζ ↦ factor_lower (w := w) hu (hZ ζ hζ))
    exact norm_pos_iff.mp (lt_of_lt_of_le (pow_pos hc _) this)
  simp only [annDen, eval_comp, eval_mul, eval_pow, eval_add, eval_X, eval_C]
  rw [add_comm w u]
  exact mul_ne_zero (pow_ne_zero _ hn) hQ

theorem annDen_coeff_zero (hu : 0 < u) (hZ : ∀ ζ ∈ Z, 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖) :
    (annDen A n u Z).coeff 0 ≠ 0 := by
  rw [coeff_zero_eq_eval_zero]; exact annDen_eval_ne hu hZ (by rw [norm_zero]; positivity)

/-- The Cauchy bound `|g_j| ≤ H_A 3^{B_Q} (2/u)^j`. -/
theorem norm_annCoeff_le__sol (hu : 0 < u) (hZ : ∀ ζ ∈ Z, 7 / 8 * u ≤ ‖(u : ℂ) - ζ‖) (j : ℕ) :
    ‖rationalCoeff (annNum A n u) (annDen A n u Z) j‖ ≤
      coeffL1Norm A * 3 ^ Multiset.card Z * (2 / u) ^ j := by
  rw [rationalCoeff_eq_analyticTaylorCoeff _ _ (annDen_coeff_zero hu hZ)]
  have hr : 0 < u / 2 := by positivity
  have hdiff : DiffContOnCl ℂ (fun w ↦ (annNum A n u).eval w / (annDen A n u Z).eval w)
      (ball 0 (u / 2)) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hr.ne']
    exact (annNum A n u).differentiable.differentiableOn.div
      (annDen A n u Z).differentiable.differentiableOn fun w hw ↦
        annDen_eval_ne hu hZ (by rw [mem_closedBall_zero_iff] at hw; linarith)
  have hbound : ∀ w ∈ sphere (0 : ℂ) (u / 2),
      ‖(annNum A n u).eval w / (annDen A n u Z).eval w‖ ≤
        coeffL1Norm A * 3 ^ Multiset.card Z := by
    intro w hw
    have hwn : ‖w‖ = u / 2 := by simpa using hw
    have hn : (u : ℂ) + w + n ≠ 0 := by
      intro h
      have := congrArg Complex.re h
      simp only [Complex.add_re, Complex.ofReal_re, Complex.natCast_re, Complex.zero_re] at this
      have := abs_le.mp (Complex.abs_re_le_norm w)
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith
    have hc : (3 / 7 : ℝ) ^ Multiset.card Z ≤ ‖(normRootPoly u Z).eval (u + w)‖ :=
      le_norm_eval_normRootPoly (by norm_num) fun ζ hζ ↦ by
        have := factor_lower (w := w) hu (hZ ζ hζ)
        rw [hwn] at this
        have e : 1 - u / 2 / (7 / 8 * u) = 3 / 7 := by field_simp; ring
        linarith
    have hQ : (normRootPoly u Z).eval (u + w) ≠ 0 :=
      norm_pos_iff.mp (lt_of_lt_of_le (by positivity) hc)
    rw [eval_annNum_div_annDen hn hQ, norm_div]
    have hA : ‖A.eval (lamCoord n (u + w))‖ ≤ coeffL1Norm A := by
      refine norm_eval_le_coeffL1Norm_of_le A (norm_lamCoord_le_one ?_)
      simp only [Complex.add_re, Complex.ofReal_re]
      have := abs_le.mp (Complex.abs_re_le_norm w)
      linarith
    rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hc)]
    calc ‖A.eval (lamCoord n (u + w))‖ ≤ coeffL1Norm A * 1 := by rw [mul_one]; exact hA
      _ ≤ coeffL1Norm A * ((3 : ℝ) ^ Multiset.card Z * (3 / 7) ^ Multiset.card Z) := by
          refine mul_le_mul_of_nonneg_left ?_ (coeffL1Norm_nonneg A)
          rw [← mul_pow]; exact one_le_pow₀ (by norm_num)
      _ ≤ coeffL1Norm A * 3 ^ Multiset.card Z * ‖(normRootPoly u Z).eval (u + w)‖ := by
          rw [← mul_assoc]
          exact mul_le_mul_of_nonneg_left hc (by positivity [coeffL1Norm_nonneg A])
  have hc := norm_analyticTaylorCoeff_le_radius hr hdiff hbound j
  refine hc.trans (le_of_eq ?_)
  rw [div_pow, div_pow, div_div_eq_mul_div, mul_div_assoc]

end Bounds

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.norm_annCoeff_le__sol := @SymBoolFunc.norm_annCoeff_le__sol
