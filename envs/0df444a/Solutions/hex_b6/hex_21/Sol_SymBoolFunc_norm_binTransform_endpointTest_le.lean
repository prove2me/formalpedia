-- Prove2me | solution 1 for SymBoolFunc.norm_binTransform_endpointTest_le
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:55.50639+00:00
-- url     : https://prove2.me/submissions/46e4b4b6-8f36-43dc-8f14-0cfc36ff56d2

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
import Definitions.hex_7c.hex_80.Def_SymBoolFunc_BinomialTransform
import Definitions.hex_3f.hex_7c.Def_SymBoolFunc_HankelRank
import Definitions.hex_f8.hex_27.Def_SymBoolFunc_FiniteRecurrence
import Definitions.hex_cf.hex_7a.Def_SymBoolFunc_TwoSidedRecurrence
import Definitions.hex_62.hex_9b.Def_SymBoolFunc_CircleCoefficients
import Definitions.hex_b9.hex_ef.Def_SymBoolFunc_AnalyticCircleSeries
import Definitions.hex_62.hex_2a.Def_SymBoolFunc_Companion
import Definitions.hex_24.hex_f3.Def_SymBoolFunc_CoefficientNorm
import Definitions.hex_20.hex_b5.Def_SymBoolFunc_RationalCoeff
import Definitions.hex_2f.hex_0a.Def_SymBoolFunc_CoefficientHilbertSpace
import Definitions.hex_d8.hex_a9.Def_SymBoolFunc_ModelSpace
import Definitions.hex_d4.hex_9b.Def_SymBoolFunc_GeometricTails
import Definitions.hex_07.hex_86.Def_SymBoolFunc_EndpointTest
import Theorems.hex_14.hex_d2.Thm_SymBoolFunc_transform_bound_arith

section

theorem ite_eq_left {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : p) :
    (if p then a else b) = a := if_pos h

theorem ite_eq_right {α : Sort*} {p : Prop} [Decidable p] {a b : α} (h : ¬p) :
    (if p then a else b) = b := if_neg h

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
open scoped ComplexConjugate

theorem eval_descPochhammer_comp_sub_one (a : ℕ) (w : ℂ) :
    ((descPochhammer ℂ a).comp (X - 1)).eval w = (descPochhammer ℂ a).eval (w - 1) := by
  rw [eval_comp]; simp

theorem geomTailPoly_eval (m : ℕ) (q : ℝ) (w : ℂ) :
    (geomTailPoly m q).eval w = ∑ a ∈ range (m + 1),
      (-1 : ℂ) ^ a * (m.choose a : ℂ) * (q : ℂ) ^ (m - a) * (1 - (q : ℂ)) ^ a /
        (a.factorial : ℂ) * (descPochhammer ℂ a).eval (w - 1) := by
  simp only [geomTailPoly, eval_finsetSum, eval_mul, eval_C, eval_descPochhammer_comp_sub_one]

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric

theorem endpointTest_eval (m : ℕ) (q u : ℝ) (x : ℂ) :
    (endpointTest m q u).eval x = (geomTailPoly m q).eval ((x - u) / 2) := by
  rw [endpointTest, eval_comp]; congr 1; simp; ring

/-- On the grid, `f(n - 2k) = ψ(t - k)`. -/
theorem endpointTest_eval_grid {m n t : ℕ} (q : ℝ) (ht : 2 * t ≤ n) (k : ℕ) :
    (endpointTest m q ((n - 2 * t : ℕ) : ℝ)).eval ((n : ℂ) - 2 * k) =
      (geomTailPoly m q).eval ((t : ℂ) - k) := by
  rw [endpointTest_eval]; congr 1
  push_cast [Nat.cast_sub ht]; ring

/-- The integer binomial coefficient `C(y, a)` for `y ∈ ℤ`, as a complex number. -/
noncomputable def zchoose (y : ℤ) (a : ℕ) : ℂ := ((Ring.choose y a : ℤ) : ℂ)

theorem descPochhammer_eval_intCast (a : ℕ) (y : ℤ) :
    (descPochhammer ℂ a).eval (y : ℂ) = (a.factorial : ℂ) * zchoose y a := by
  rw [← descPochhammer_eval_cast, eval_eq_smeval, Ring.descPochhammer_eq_factorial_smul_choose,
    nsmul_eq_mul, zchoose]
  push_cast; ring

/-- Chu–Vandermonde: `∑_i C(N, i) C(y, j - i) = C(N + y, j)` for integers `y`. -/
theorem sum_choose_mul_zchoose (N : ℕ) (y : ℤ) (j : ℕ) :
    ∑ i ∈ range (j + 1), (N.choose i : ℂ) * zchoose y (j - i) = zchoose ((N : ℤ) + y) j := by
  rw [zchoose, Ring.add_choose_eq j (Commute.all _ _), Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  push_cast
  refine sum_congr rfl fun i _ ↦ ?_
  rw [Ring.choose_natCast, zchoose]
  push_cast; ring

/-- `ψ_{m,q}(y) = ∑_a c_a C(y - 1, a)` at integers `y`, with
`c_a = (-1)^a C(m,a) q^{m-a} (1-q)^a`. -/
theorem geomTailPoly_eval_intCast (m : ℕ) (q : ℝ) (y : ℤ) :
    (geomTailPoly m q).eval (y : ℂ) = ∑ a ∈ range (m + 1),
      (-1 : ℂ) ^ a * (m.choose a : ℂ) * (q : ℂ) ^ (m - a) * (1 - (q : ℂ)) ^ a *
        zchoose (y - 1) a := by
  rw [geomTailPoly_eval]
  refine sum_congr rfl fun a _ ↦ ?_
  have h : (y : ℂ) - 1 = ((y - 1 : ℤ) : ℂ) := by push_cast; ring
  rw [h, descPochhammer_eval_intCast]
  have : (a.factorial : ℂ) ≠ 0 := by exact_mod_cast a.factorial_ne_zero
  field_simp

/-- `e_a(x) = ∑_k C(n,k) p^k (1-p)^{n-k} C(t - 1 - k, a)` with `p = (n - x)/(2n)`. -/
noncomputable def endMoment (n t a : ℕ) (x : ℂ) : ℂ :=
  ∑ k ∈ range (n + 1), (n.choose k : ℂ) * ((n - x) / (2 * n)) ^ k * ((n + x) / (2 * n)) ^ (n - k) *
    zchoose ((t : ℤ) - 1 - k) a

theorem binTransform_endpointTest_eval {m n t : ℕ} (q : ℝ) (ht : 2 * t ≤ n) (x : ℂ) :
    (binTransform n (endpointTest m q ((n - 2 * t : ℕ) : ℝ))).eval x =
      ∑ a ∈ range (m + 1), (-1 : ℂ) ^ a * (m.choose a : ℂ) * (q : ℂ) ^ (m - a) *
        (1 - (q : ℂ)) ^ a * endMoment n t a x := by
  simp only [binTransform, eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_add,
    eval_X, endMoment, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun k _ ↦ ?_
  rw [endpointTest_eval_grid q ht k]
  have hk : (t : ℂ) - k = ((t - k : ℤ) : ℂ) := by push_cast; ring
  rw [hk, geomTailPoly_eval_intCast, mul_sum, sum_mul, sum_mul]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [show ((t : ℤ) - k - 1) = (t : ℤ) - 1 - k by ring]
  field_simp

theorem coeff_one_add_C_mul_X_pow (a : ℂ) (n j : ℕ) :
    ((1 + C a * X) ^ n).coeff j = (n.choose j : ℂ) * a ^ j := by
  have h : (1 + C a * X) ^ n = ∑ k ∈ range (n + 1), C ((n.choose k : ℂ) * a ^ k) * X ^ k := by
    rw [add_comm, add_pow]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [one_pow, mul_one, mul_pow, ← C_pow, C_mul, ← C_eq_natCast]
    ring
  rw [h, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  by_cases hj : j ≤ n
  · rw [ite_eq_left (mem_range.mpr (by omega))]
  · rw [ite_eq_right (by simp; omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- The factorial-moment identity: `∑_k C(n,k) p^k a^{n-k} C(n-k, j) = C(n,j) a^j` for
`p + a = 1`. -/
theorem sum_choose_moment (n j : ℕ) {p a : ℂ} (hpa : p + a = 1) :
    ∑ k ∈ range (n + 1), (n.choose k : ℂ) * p ^ k * a ^ (n - k) * ((n - k).choose j : ℂ) =
      (n.choose j : ℂ) * a ^ j := by
  have hpoly : ∑ k ∈ range (n + 1), C ((n.choose k : ℂ) * p ^ k * a ^ (n - k)) *
      (1 + X) ^ (n - k) = (1 + C a * X) ^ n := by
    have h1 : (1 + C a * X : ℂ[X]) = C p + C a * (1 + X) := by
      rw [mul_add, mul_one, ← add_assoc, ← C_add, hpa, C_1]
    rw [h1, add_pow]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← C_pow, ← C_pow]
    simp only [C_mul, C_pow]
    rw [C_eq_natCast]
    ring
  have := congrArg (fun P : ℂ[X] ↦ P.coeff j) hpoly
  simp only [finsetSum_coeff, coeff_C_mul, coeff_one_add_X_pow] at this
  rw [this, coeff_one_add_C_mul_X_pow]

/-- `e_a(x)` is the `a`-th Taylor coefficient of `(1 + a_x z)^n / (1+z)^{n-t+1}`, where
`a_x = (n + x)/(2n)`. -/
theorem endMoment_eq_rationalCoeff {n t : ℕ} (hn : 0 < n) (ht : t ≤ n) (x : ℂ) (a : ℕ) :
    endMoment n t a x =
      rationalCoeff ((1 + C ((n + x) / (2 * n)) * X) ^ n) ((1 + X) ^ (n - t + 1)) a := by
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hD : ((1 + X : ℂ[X]) ^ (n - t + 1)).coeff 0 ≠ 0 := by
    rw [coeff_one_add_X_pow]; simp
  have key : ∀ j, ∑ i ∈ range (j + 1), ((1 + X : ℂ[X]) ^ (n - t + 1)).coeff i *
      endMoment n t (j - i) x = ((1 + C ((n + x) / (2 * n)) * X) ^ n).coeff j := by
    intro j
    rw [coeff_one_add_C_mul_X_pow]
    simp only [coeff_one_add_X_pow, endMoment, mul_sum]
    rw [sum_comm]
    rw [← sum_choose_moment n j (p := (n - x) / (2 * n)) (a := (n + x) / (2 * n))
      (by field_simp; ring)]
    refine sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (mem_range.mp hk)
    have h1 := sum_choose_mul_zchoose (n - t + 1) ((t : ℤ) - 1 - k) j
    have h2 : ((n - t + 1 : ℕ) : ℤ) + ((t : ℤ) - 1 - k) = ((n - k : ℕ) : ℤ) := by
      push_cast [Nat.cast_sub ht, Nat.cast_sub hkn]; ring
    rw [h2, zchoose, Ring.choose_natCast] at h1
    calc _ = (n.choose k : ℂ) * ((n - x) / (2 * n)) ^ k * ((n + x) / (2 * n)) ^ (n - k) *
          ∑ i ∈ range (j + 1), ((n - t + 1).choose i : ℂ) * zchoose ((t : ℤ) - 1 - k) (j - i) := by
          rw [mul_sum]; exact sum_congr rfl fun i _ ↦ by ring
      _ = _ := by rw [h1]; push_cast; ring
  have := eq_of_convolution_eq _ hD (fun a ↦ endMoment n t a x) (rationalCoeff _ _)
    (fun j ↦ by rw [key j, rationalCoeff_convolution _ _ hD])
  exact congrFun this a

theorem coeff_C_mul_X_add_C_pow (b c : ℂ) (m j : ℕ) :
    ((C b * X + C c) ^ m).coeff j = (m.choose j : ℂ) * b ^ j * c ^ (m - j) := by
  have h : (C b * X + C c) ^ m =
      ∑ k ∈ range (m + 1), C ((m.choose k : ℂ) * b ^ k * c ^ (m - k)) * X ^ k := by
    rw [add_pow]
    refine sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow, ← C_pow, ← C_pow, C_mul, C_mul, ← C_eq_natCast]
    ring
  rw [h, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [sum_ite_eq]
  by_cases hj : j ≤ m
  · rw [ite_eq_left (mem_range.mpr (by omega))]
  · rw [ite_eq_right (by simp; omega), Nat.choose_eq_zero_of_lt (by omega)]; simp

/-- The transform of the endpoint test as a Taylor coefficient:
`H_ψ(x) = [z^m] (q z - g)^m (1 + a_x z)^n / (1 + z)^{n-t+1}`. -/
theorem binTransform_endpointTest_eq_taylor {m n t : ℕ} (hn : 0 < n) (q : ℝ) (ht : 2 * t ≤ n)
    (x : ℂ) :
    (binTransform n (endpointTest m q ((n - 2 * t : ℕ) : ℝ))).eval x =
      analyticTaylorCoeff (fun z ↦ ((C (q : ℂ) * X + C (-(1 - (q : ℂ)))) ^ m).eval z *
        (((1 + C ((n + x) / (2 * n)) * X) ^ n).eval z / ((1 + X) ^ (n - t + 1)).eval z)) m := by
  set N : ℂ[X] := (1 + C ((n + x) / (2 * n)) * X) ^ n with hN
  set D : ℂ[X] := (1 + X) ^ (n - t + 1) with hD
  set Qp : ℂ[X] := (C (q : ℂ) * X + C (-(1 - (q : ℂ)))) ^ m with hQp
  have hD0 : D.coeff 0 ≠ 0 := by rw [hD, coeff_one_add_X_pow]; simp
  have hDe : D.eval 0 ≠ 0 := by rwa [← coeff_zero_eq_eval_zero]
  have hg : AnalyticAt ℂ (fun z ↦ N.eval z / D.eval z) 0 :=
    (N.differentiable.analyticAt 0).div (D.differentiable.analyticAt 0) hDe
  rw [binTransform_endpointTest_eval q ht, analyticTaylorCoeff_mul (f := fun z ↦ Qp.eval z)
    (g := fun z ↦ N.eval z / D.eval z) (Qp.differentiable.analyticAt 0) hg]
  rw [← sum_range_reflect]
  refine sum_congr rfl fun a ha ↦ ?_
  have ha' : a ≤ m := Nat.lt_succ_iff.mp (mem_range.mp ha)
  rw [show m + 1 - 1 - a = m - a by omega, analyticTaylorCoeff_polynomial,
    ← rationalCoeff_eq_analyticTaylorCoeff N D hD0, ← endMoment_eq_rationalCoeff hn (by omega),
    hQp, coeff_C_mul_X_add_C_pow, show m - (m - a) = a by omega, Nat.choose_symm ha',
    neg_pow (1 - (q : ℂ))]
  ring

theorem norm_one_add_le_exp (w : ℂ) : ‖1 + w‖ ≤ Real.exp (w.re + ‖w‖ ^ 2 / 2) := by
  have h1 : ‖1 + w‖ ^ 2 = 1 + 2 * w.re + ‖w‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have h2 : ‖1 + w‖ ^ 2 ≤ Real.exp (w.re + ‖w‖ ^ 2 / 2) ^ 2 := by
    rw [h1, ← Real.exp_nat_mul]
    have := Real.add_one_le_exp (2 * w.re + ‖w‖ ^ 2)
    push_cast
    rw [show (2 : ℝ) * (w.re + ‖w‖ ^ 2 / 2) = 2 * w.re + ‖w‖ ^ 2 by ring]
    linarith
  exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le h2

theorem exp_le_one_add {y : ℝ} (hy : |y| ≤ 1 / 2) : Real.exp (y - 2 * y ^ 2) ≤ 1 + y := by
  have h := Real.abs_log_sub_add_sum_range_le (x := -y) (by rw [abs_neg]; linarith) 1
  simp only [range_one, sum_singleton, zero_add, pow_one, Nat.cast_zero, div_one,
    sub_neg_eq_add, abs_neg] at h
  have hpos : 0 < 1 + y := by have := neg_abs_le y; linarith
  have h2 : |y| ^ 2 / (1 - |y|) ≤ 2 * y ^ 2 := by
    rw [div_le_iff₀ (by linarith), sq_abs]
    nlinarith [sq_nonneg y, abs_nonneg y]
  have h3 : y - 2 * y ^ 2 ≤ Real.log (1 + y) := by
    have h' := (abs_le.mp (h.trans h2)).1
    linarith
  calc Real.exp (y - 2 * y ^ 2) ≤ Real.exp (Real.log (1 + y)) := Real.exp_le_exp.mpr h3
    _ = 1 + y := Real.exp_log hpos

theorem exp_le_norm_one_add {z : ℂ} (hz : ‖z‖ ≤ 1 / 4) :
    Real.exp (z.re - 4 * ‖z‖ ^ 2) ≤ ‖1 + z‖ := by
  have hre : |z.re| ≤ ‖z‖ := Complex.abs_re_le_norm z
  have h1 : ‖1 + z‖ ^ 2 = 1 + 2 * z.re + ‖z‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp; ring
  have hy : |2 * z.re| ≤ 1 / 2 := by rw [abs_mul, abs_two]; linarith
  have h2 := exp_le_one_add hy
  have h3 : (2 * z.re) ^ 2 ≤ 4 * ‖z‖ ^ 2 := by
    rw [mul_pow, ← sq_abs z.re]; nlinarith [abs_nonneg z.re]
  have h4 : Real.exp (z.re - 4 * ‖z‖ ^ 2) ^ 2 ≤ ‖1 + z‖ ^ 2 := by
    rw [← Real.exp_nat_mul, h1]
    have : Real.exp ((2 : ℕ) * (z.re - 4 * ‖z‖ ^ 2)) ≤ Real.exp (2 * z.re - 2 * (2 * z.re) ^ 2) :=
      Real.exp_le_exp.mpr (by push_cast; linarith)
    nlinarith [sq_nonneg ‖z‖]
  exact le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) h4

/-- The local bound for the transform of the endpoint test (`eq:local-norm-bound`):
`|H_ψ(x)| ≤ (24 (1 + g V₀/m))^m` on `|x| ≤ 16u`, with `V₀ = 17u/2`. -/
theorem norm_binTransform_endpointTest_le__sol {m n t : ℕ} (hm : 1 ≤ m) {q : ℝ} (hq : 0 < q)
    (hq1 : q < 1) (h2t : 2 * t < n) (hu1 : (1 : ℝ) ≤ ((n - 2 * t : ℕ) : ℝ))
    (hmn : (m : ℝ) * (n + 1) ≤ 2 * ((n - 2 * t : ℕ) : ℝ) ^ 2)
    (h16 : 16 * ((n - 2 * t : ℕ) : ℝ) ≤ n) {x : ℂ} (hx : ‖x‖ ≤ 16 * ((n - 2 * t : ℕ) : ℝ)) :
    ‖(binTransform n (endpointTest m q ((n - 2 * t : ℕ) : ℝ))).eval x‖ ≤
      (24 * (1 + (1 - q) * (17 / 2 * ((n - 2 * t : ℕ) : ℝ)) / m)) ^ m := by
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [binTransform_endpointTest_eq_taylor hn q h2t.le x]
  have huC : (((n - 2 * t : ℕ) : ℝ) : ℂ) = (n : ℂ) - 2 * t := by
    push_cast [Nat.cast_sub h2t.le]; ring
  generalize hu : ((n - 2 * t : ℕ) : ℝ) = u at hu1 hmn h16 hx huC ⊢
  set g : ℝ := 1 - q with hg
  have hg0 : 0 ≤ g := by rw [hg]; linarith
  have hg1 : g ≤ 1 := by rw [hg]; linarith
  have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm
  set ϱ : ℝ := m / (4 * (17 / 2 * u + m + 1)) with hϱ
  have hϱ0 : 0 < ϱ := by rw [hϱ]; positivity
  have hϱ14 : ϱ ≤ 1 / 4 := by
    rw [hϱ, div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  set a : ℂ := ((n : ℂ) + x) / (2 * n) with ha
  set N : ℂ[X] := (1 + C a * X) ^ n with hN
  set e : ℕ := n - t + 1 with he
  set D : ℂ[X] := (1 + X) ^ e with hD
  set Qp : ℂ[X] := (C (q : ℂ) * X + C (-(1 - (q : ℂ)))) ^ m with hQp
  have hDne : ∀ z : ℂ, ‖z‖ ≤ ϱ → D.eval z ≠ 0 := by
    intro z hz
    rw [hD, eval_pow, eval_add, eval_one, eval_X]
    refine pow_ne_zero _ fun h ↦ ?_
    have : z = -1 := by linear_combination h
    rw [this, norm_neg, norm_one] at hz; linarith
  have hdiff : DiffContOnCl ℂ (fun z ↦ Qp.eval z * (N.eval z / D.eval z)) (ball 0 ϱ) := by
    apply DifferentiableOn.diffContOnCl
    rw [closure_ball 0 hϱ0.ne']
    exact Qp.differentiable.differentiableOn.mul (N.differentiable.differentiableOn.div
      D.differentiable.differentiableOn fun z hz ↦ hDne z (by simpa using hz))
  have hanorm : ‖a‖ ≤ 1 := by
    rw [ha, norm_div,
      div_le_one (by rw [norm_mul, Complex.norm_two, Complex.norm_natCast]; positivity)]
    calc ‖(n : ℂ) + x‖ ≤ n + ‖x‖ := (norm_add_le _ _).trans (by simp)
      _ ≤ ‖(2 : ℂ) * n‖ := by
          rw [norm_mul, Complex.norm_two, Complex.norm_natCast]; linarith
  have hlin : (n : ℂ) * a - e = (x - u) / 2 - 1 := by
    rw [ha, he]; push_cast [Nat.cast_sub (by omega : t ≤ n)]
    field_simp
    linear_combination huC
  have hbound : ∀ z ∈ sphere (0 : ℂ) ϱ, ‖Qp.eval z * (N.eval z / D.eval z)‖ ≤
      (ϱ + g) ^ m * Real.exp ((‖x - u‖ / 2 + 1) * ϱ + 5 * (n + 1) * ϱ ^ 2) := by
    intro z hz
    have hzϱ : ‖z‖ = ϱ := by simpa using hz
    have hQ : ‖Qp.eval z‖ ≤ (ϱ + g) ^ m := by
      rw [hQp, eval_pow, norm_pow]
      refine pow_le_pow_left₀ (norm_nonneg _) ?_ m
      simp only [eval_add, eval_mul, eval_C, eval_X]
      calc ‖(q : ℂ) * z + -(1 - (q : ℂ))‖ ≤ ‖(q : ℂ) * z‖ + ‖-(1 - (q : ℂ))‖ := norm_add_le _ _
        _ ≤ ϱ + g := by
            rw [norm_mul, norm_neg, hzϱ, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq,
              show (1 : ℂ) - q = ((1 - q : ℝ) : ℂ) by push_cast; ring, Complex.norm_real,
              Real.norm_eq_abs, abs_of_nonneg hg0]
            nlinarith
    have hNz : ‖N.eval z‖ ≤ Real.exp ((a * z).re + ‖a * z‖ ^ 2 / 2) ^ n := by
      rw [hN, eval_pow, norm_pow]
      simp only [eval_add, eval_one, eval_mul, eval_C, eval_X]
      exact pow_le_pow_left₀ (norm_nonneg _) (norm_one_add_le_exp _) n
    have hDz : Real.exp (z.re - 4 * ‖z‖ ^ 2) ^ e ≤ ‖D.eval z‖ := by
      rw [hD, eval_pow, norm_pow]
      simp only [eval_add, eval_one, eval_X]
      exact pow_le_pow_left₀ (Real.exp_pos _).le (exp_le_norm_one_add (by linarith)) e
    have hDpos : 0 < ‖D.eval z‖ := lt_of_lt_of_le (by positivity) hDz
    have hratio : ‖N.eval z / D.eval z‖ ≤
        Real.exp ((‖x - u‖ / 2 + 1) * ϱ + 5 * (n + 1) * ϱ ^ 2) := by
      rw [norm_div, div_le_iff₀ hDpos]
      refine hNz.trans ?_
      refine le_trans ?_ (mul_le_mul_of_nonneg_left hDz (Real.exp_pos _).le)
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_le_exp]
      have hre : (n : ℝ) * (a * z).re - e * z.re = (((x - u) / 2 - 1) * z).re := by
        rw [← hlin, sub_mul, Complex.sub_re, mul_assoc]
        simp
      have hre2 : (((x - u) / 2 - 1) * z).re ≤ (‖x - u‖ / 2 + 1) * ϱ := by
        refine (Complex.re_le_norm _).trans ?_
        rw [norm_mul, hzϱ]
        refine mul_le_mul_of_nonneg_right ?_ hϱ0.le
        calc ‖(x - u) / 2 - 1‖ ≤ ‖(x - u) / 2‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
          _ = ‖x - u‖ / 2 + 1 := by rw [norm_div, Complex.norm_two, norm_one]
      have haz : ‖a * z‖ ^ 2 ≤ ϱ ^ 2 := by
        rw [norm_mul, hzϱ]; exact pow_le_pow_left₀ (by positivity) (by nlinarith) 2
      have heR : (e : ℝ) ≤ n + 1 := by
        rw [he]; push_cast [Nat.cast_sub (by omega : t ≤ n)]; linarith
      rw [hzϱ]
      nlinarith [Nat.cast_nonneg (α := ℝ) e]
    rw [norm_mul]
    exact mul_le_mul hQ hratio (norm_nonneg _) (by positivity)
  have hc := norm_analyticTaylorCoeff_le_radius hϱ0 hdiff hbound m
  refine hc.trans ?_
  have hX : ‖x - u‖ ≤ 17 * u := (norm_sub_le _ _).trans (by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith)]; linarith)
  exact transform_bound_arith hm hu1 hg0 hg1 hϱ hX hmn (Nat.cast_nonneg n)

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.norm_binTransform_endpointTest_le__sol := @SymBoolFunc.norm_binTransform_endpointTest_le__sol
