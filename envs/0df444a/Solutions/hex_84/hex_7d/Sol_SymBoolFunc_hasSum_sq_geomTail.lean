-- Prove2me | solution 1 for SymBoolFunc.hasSum_sq_geomTail
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:50:54.877628+00:00
-- url     : https://prove2.me/submissions/fe6152f2-746e-4ec9-9c90-e0f5a56f02c4

import Mathlib
import Definitions.hex_47.hex_94.Def_SymBoolFunc_Basic
import Definitions.hex_38.hex_e7.Def_SymBoolFunc_Moments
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
import Theorems.hex_d2.hex_89.Thm_SymBoolFunc_rationalCoeff_geomTail

section

namespace SymBoolFunc

open MeasureTheory Polynomial
open scoped ComplexConjugate

theorem unitCircleParam_pow (k : ℕ) (t : AddCircle (1 : ℝ)) :
    unitCircleParam t ^ k = fourier (k : ℤ) t := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, ih, Nat.cast_add, Nat.cast_one, fourier_add]
    rfl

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

open Metric MeasureTheory

theorem exists_larger_analytic_disk {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    ∃ r : ℝ, 1 < r ∧ AnalyticOnNhd ℂ f (closedBall 0 r) := by
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_cthickening_subset_open
    (isOpen_analyticAt ℂ f) hf
  rw [cthickening_closedBall hδ.le zero_le_one] at hsub
  exact ⟨δ + 1, by linarith, hsub⟩

theorem summable_norm_analyticTaylorCoeff {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    Summable (fun n ↦ ‖analyticTaylorCoeff f n‖) := by
  obtain ⟨r, hr, hfr⟩ := exists_larger_analytic_disk hf
  obtain ⟨A, hA⟩ := (isCompact_sphere (0 : ℂ) r).exists_bound_of_continuousOn
    (hfr.continuousOn.mono sphere_subset_closedBall)
  have hs : Summable (fun n : ℕ ↦ A * (r⁻¹) ^ n) :=
    (summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀ hr)).mul_left A
  apply hs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
  simpa only [div_eq_mul_inv, inv_pow] using norm_analyticTaylorCoeff_le_radius
    (zero_lt_one.trans hr)
    ((hfr.differentiableOn.mono closure_ball_subset_closedBall).diffContOnCl) hA n

theorem hasSum_analytic_circle_series {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (fun n : ℕ ↦ analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) (analyticCircleMap f hf) := by
  have hs : Summable (fun n : ℕ ↦ analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) := by
    apply Summable.of_norm
    simpa only [norm_smul, fourier_norm, mul_one] using summable_norm_analyticTaylorCoeff hf
  have he : (∑' n : ℕ, analyticTaylorCoeff f n • (fourier (n : ℤ) :
      C(AddCircle (1 : ℝ), ℂ))) = analyticCircleMap f hf := by
    ext t
    apply ((ContinuousMap.evalCLM ℂ t).hasSum hs.hasSum).unique
    obtain ⟨r, hr, hfr⟩ := exists_larger_analytic_disk hf
    have ht : unitCircleParam t ∈ ball (0 : ℂ) r := by
      simpa only [mem_ball, dist_zero_right, norm_unitCircleParam] using hr
    convert Complex.hasSum_taylorSeries_on_ball
      (hfr.differentiableOn.mono ball_subset_closedBall) ht using 1 <;> try with_reducible_and_instances rfl
    · ext n
      simp only [ContinuousMap.evalCLM_apply, ContinuousMap.smul_apply,
        ← unitCircleParam_pow, analyticTaylorCoeff, sub_zero, smul_eq_mul]
      ring
    · rfl
  exact he ▸ hs.hasSum

noncomputable def circleFourierCoeffCLM (k : ℤ) : C(AddCircle (1 : ℝ), ℂ) →L[ℂ] ℂ :=
  (lp.evalCLM ℂ (fun _ : ℤ ↦ ℂ) 2 k).comp
    (fourierBasis.repr.toContinuousLinearEquiv.toContinuousLinearMap.comp
      (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ))

theorem circleFourierCoeffCLM_apply (k : ℤ) (f : C(AddCircle (1 : ℝ), ℂ)) :
    circleFourierCoeffCLM k f = fourierCoeff f k := by
  change fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f) k = _
  rw [fourierBasis_repr, fourierCoeff_toLp]

theorem fourierCoeff_analyticCircleMap_nat {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (k : ℕ) :
    fourierCoeff (analyticCircleMap f hf) (k : ℤ) = analyticTaylorCoeff f k := by
  have hs := (circleFourierCoeffCLM k).hasSum (hasSum_analytic_circle_series hf)
  simp only [map_smul, circleFourierCoeffCLM_apply,
    fourierCoeff_fourier] at hs
  have he : (fun n : ℕ ↦ analyticTaylorCoeff f n •
      (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) (k : ℤ)) =
      (Pi.single k (analyticTaylorCoeff f k) : ℕ → ℂ) := by
    funext n
    by_cases hn : n = k
    · subst n
      simp
    · simp [hn, Ne.symm hn]
  rw [he] at hs
  apply hs.unique
  simpa only [Pi.single_eq_same] using
    (hasSum_single (f := (Pi.single k (analyticTaylorCoeff f k) : ℕ → ℂ)) k
      (fun n hn ↦ by simp [hn]))

theorem fourierCoeff_analyticCircleMap_neg {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) {k : ℤ} (hk : k < 0) :
    fourierCoeff (analyticCircleMap f hf) k = 0 := by
  have hs := (circleFourierCoeffCLM k).hasSum (hasSum_analytic_circle_series hf)
  simp only [map_smul, circleFourierCoeffCLM_apply,
    fourierCoeff_fourier] at hs
  have he : (fun n : ℕ ↦ analyticTaylorCoeff f n •
      (Pi.single (n : ℤ) (1 : ℂ) : ℤ → ℂ) k) = 0 := by
    funext n
    have hnk : k ≠ (n : ℤ) := ne_of_lt (hk.trans_le (Int.natCast_nonneg n))
    simp [hnk]
  rw [he] at hs
  exact hs.unique hasSum_zero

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

open Metric MeasureTheory Polynomial Finset
open scoped ComplexConjugate

theorem hasSum_circle_inner (f g : C(AddCircle (1 : ℝ), ℂ)) :
    HasSum (fun k : ℤ ↦ fourierCoeff g k * conj (fourierCoeff f k))
      (∫ t, g t * conj (f t) ∂AddCircle.haarAddCircle) := by
  have hs := lp.hasSum_inner (𝕜 := ℂ)
    (fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ f))
    (fourierBasis.repr (ContinuousMap.toLp 2 AddCircle.haarAddCircle ℂ g))
  simpa only [fourierBasis.repr.inner_map_map, fourierBasis_repr, fourierCoeff_toLp,
    RCLike.inner_apply, ContinuousMap.inner_toLp] using hs

theorem hasSum_analytic_circle_inner {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ analyticTaylorCoeff g k * conj (analyticTaylorCoeff f k))
      (∫ t, g (unitCircleParam t) * conj (f (unitCircleParam t))
        ∂AddCircle.haarAddCircle) := by
  have hs := hasSum_circle_inner (analyticCircleMap f hf) (analyticCircleMap g hg)
  have hzero (k : ℤ) (hk : k ∉ Set.range (Nat.cast : ℕ → ℤ)) :
      fourierCoeff (analyticCircleMap g hg) k *
        conj (fourierCoeff (analyticCircleMap f hf) k) = 0 := by
    have hk0 : k < 0 := by
      by_contra h
      obtain ⟨n, rfl⟩ := Int.eq_ofNat_of_zero_le (le_of_not_gt h)
      exact hk ⟨n, rfl⟩
    rw [fourierCoeff_analyticCircleMap_neg hg hk0, zero_mul]
  have hn := ((Nat.cast_injective : Function.Injective (Nat.cast : ℕ → ℤ)).hasSum_iff
    hzero).mpr hs
  simp only [Function.comp_def, fourierCoeff_analyticCircleMap_nat] at hn
  simpa only [analyticCircleMap_apply] using hn

theorem hasSum_analytic_circle_inner_re {f g : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (hg : AnalyticOnNhd ℂ g (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ (analyticTaylorCoeff g k * conj (analyticTaylorCoeff f k)).re)
      (∫ t, (g (unitCircleParam t) * conj (f (unitCircleParam t))).re
        ∂AddCircle.haarAddCircle) := by
  have hc := (analyticCircleMap g hg).continuous.mul
    (Complex.continuous_conj.comp (analyticCircleMap f hf).continuous)
  have hi : Integrable (fun t ↦ g (unitCircleParam t) * conj (f (unitCircleParam t)))
      AddCircle.haarAddCircle :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hs := Complex.hasSum_re (hasSum_analytic_circle_inner hf hg)
  convert hs using 1
  exact (show (∫ t, (g (unitCircleParam t) * conj (f (unitCircleParam t))).re
    ∂AddCircle.haarAddCircle) =
      (∫ t, g (unitCircleParam t) * conj (f (unitCircleParam t))
        ∂AddCircle.haarAddCircle).re from integral_re hi)

theorem hasSum_sq_analyticTaylorCoeff {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    HasSum (fun k : ℕ ↦ ‖analyticTaylorCoeff f k‖ ^ 2)
      (∫ t, ‖f (unitCircleParam t)‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  simpa only [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re] using
    hasSum_analytic_circle_inner_re hf hf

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

open Polynomial Finset Metric MeasureTheory
open scoped ComplexConjugate

theorem analyticOnNhd_quot {N D : ℂ[X]} {s : Set ℂ} (hD : ∀ z ∈ s, D.eval z ≠ 0) :
    AnalyticOnNhd ℂ (fun z ↦ N.eval z / D.eval z) s := fun z hz ↦
  (N.differentiable.analyticAt z).div (D.differentiable.analyticAt z) (hD z hz)

theorem hasSum_sq_rationalCoeff {N D : ℂ[X]} (hD : ∀ z ∈ closedBall (0 : ℂ) 1, D.eval z ≠ 0) :
    HasSum (fun j ↦ ‖rationalCoeff N D j‖ ^ 2)
      (circleNormSq (fun z ↦ N.eval z / D.eval z)) := by
  have hD0 : D.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact hD 0 (by simp)
  simpa only [circleNormSq, rationalCoeff_eq_analyticTaylorCoeff N D hD0] using
    hasSum_sq_analyticTaylorCoeff (analyticOnNhd_quot hD)

theorem rationalCoeff_comp_scale (N D : ℂ[X]) (hD : D.coeff 0 ≠ 0) (r : ℂ) (j : ℕ) :
    rationalCoeff (N.comp (C r * X)) (D.comp (C r * X)) j = r ^ j * rationalCoeff N D j := by
  have hD' : (D.comp (C r * X)).coeff 0 ≠ 0 := by simpa using hD
  have h := eq_of_convolution_eq (D.comp (C r * X)) hD'
    (rationalCoeff (N.comp (C r * X)) (D.comp (C r * X))) (fun j ↦ r ^ j * rationalCoeff N D j)
    (fun m ↦ by
      rw [rationalCoeff_convolution _ _ hD' m, comp_C_mul_X_coeff,
        ← rationalCoeff_convolution N D hD m, sum_mul]
      apply sum_congr rfl; intro i hi
      have hi' : i ≤ m := Nat.lt_succ_iff.mp (mem_range.mp hi)
      rw [comp_C_mul_X_coeff, show m = i + (m - i) by omega, pow_add]
      simp only [Nat.add_sub_cancel_left]
      ring)
  exact congrFun h j

theorem rationalCoeff_kernel (c : ℂ) (j : ℕ) : rationalCoeff 1 (1 - C c * X) j = c ^ j := by
  have hD : (1 - C c * X).coeff 0 ≠ 0 := by simp
  have h := eq_of_convolution_eq (1 - C c * X) hD (rationalCoeff 1 (1 - C c * X))
    (fun j ↦ c ^ j) (fun m ↦ by
      rw [rationalCoeff_convolution _ _ hD m]
      rcases m with _ | m
      · simp
      · rw [sum_range_succ', sum_range_succ']
        simp only [coeff_sub, coeff_one, coeff_C_mul, coeff_X]
        rw [sum_eq_zero (fun i _ ↦ by simp)]
        simp [pow_succ]; ring)
  exact congrFun h j

theorem kernel_ne_zero {a z : ℂ} (h : ‖a‖ * ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h0
  have : conj a * z = 1 := by linear_combination -h0
  have h1 := congrArg norm this
  rw [norm_mul, Complex.norm_conj, norm_one] at h1
  linarith

theorem norm_blaschke_eq_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ = 1) :
    ‖(z - a) / (1 - conj a * z)‖ = 1 := by
  have hz1 : z * conj z = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz]; simp
  have hne : 1 - conj a * z ≠ 0 := kernel_ne_zero (by rw [hz, mul_one]; exact ha)
  have e : 1 - conj a * z = z * conj (z - a) := by rw [map_sub]; linear_combination (-1 : ℂ) * hz1
  have hza : z - a ≠ 0 := by
    intro h0; rw [sub_eq_zero] at h0; rw [h0] at hz; linarith
  rw [norm_div, e, norm_mul, hz, one_mul, Complex.norm_conj]
  exact div_self (norm_ne_zero_iff.mpr hza)

end SymBoolFunc

end

section

namespace SymBoolFunc

open Polynomial Finset Metric
open scoped ComplexConjugate

theorem hasSum_sq_geomTail__sol (m : ℕ) {q : ℝ} (hq : 0 < q) (hq1 : q < 1) :
    HasSum (fun i : ℕ ↦ q ^ i * ‖(geomTailPoly m q).eval ((i + 1 : ℕ) : ℂ)‖ ^ 2)
      (q ^ m / (1 - q)) := by
  set sq := Real.sqrt q with hsq
  have hsq0 : 0 < sq := Real.sqrt_pos.mpr hq
  have hsq2 : sq ^ 2 = q := Real.sq_sqrt hq.le
  have hsq1 : sq < 1 := by rw [hsq, Real.sqrt_lt' one_pos]; simpa using hq1
  set r : ℂ := (sq : ℂ) with hr
  have hrn : ‖r‖ = sq := by rw [hr, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsq0]
  set N : ℂ[X] := (C (q : ℂ) - X) ^ m with hN
  set D : ℂ[X] := (1 - X) ^ (m + 1) with hD
  have hD0 : D.coeff 0 ≠ 0 := by simp [hD, coeff_zero_eq_eval_zero]
  have hball : ∀ z ∈ closedBall (0 : ℂ) 1, ‖r * z‖ < 1 := fun z hz ↦ by
    rw [norm_mul, hrn]
    have : ‖z‖ ≤ 1 := by simpa using hz
    nlinarith [norm_nonneg z]
  have hne : ∀ z ∈ closedBall (0 : ℂ) 1, (1 : ℂ) - r * z ≠ 0 := fun z hz h ↦ by
    have h1 : r * z = 1 := (sub_eq_zero.mp h).symm
    have := hball z hz
    rw [h1, norm_one] at this
    exact lt_irrefl _ this
  have hD' : ∀ z ∈ closedBall (0 : ℂ) 1, (D.comp (C r * X)).eval z ≠ 0 := fun z hz ↦ by
    simp only [hD, eval_comp, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X]
    exact pow_ne_zero _ (hne z hz)
  have h1 := hasSum_sq_rationalCoeff (N := N.comp (C r * X)) hD'
  simp_rw [rationalCoeff_comp_scale N D hD0 r, hN, hD, rationalCoeff_geomTail] at h1
  have hk' : ∀ z ∈ closedBall (0 : ℂ) 1, (1 - C r * X : ℂ[X]).eval z ≠ 0 := fun z hz ↦ by
    simpa using hne z hz
  have h2 := hasSum_sq_rationalCoeff (N := 1) hk'
  simp_rw [show ∀ j : ℕ, rationalCoeff 1 (1 - C r * X) j = r ^ j from fun j ↦ by
    have := rationalCoeff_kernel r j; simpa using this] at h2
  have hrq : ∀ j : ℕ, ‖r ^ j‖ ^ 2 = q ^ j := fun j ↦ by
    rw [norm_pow, hrn, ← pow_mul, mul_comm, pow_mul, hsq2]
  simp_rw [hrq] at h2
  have hF2 : circleNormSq (fun z ↦ (1 : ℂ[X]).eval z / (1 - C r * X).eval z) = (1 - q)⁻¹ :=
    h2.unique (hasSum_geometric_of_lt_one hq.le hq1)
  have h3 : circleNormSq (fun z ↦ (((C (q : ℂ) - X) ^ m : ℂ[X]).comp (C r * X)).eval z /
      (((1 - X) ^ (m + 1) : ℂ[X]).comp (C r * X)).eval z) =
      q ^ m * circleNormSq (fun z ↦ (1 : ℂ[X]).eval z / (1 - C r * X).eval z) := by
    unfold circleNormSq
    rw [← MeasureTheory.integral_const_mul]
    congr 1
    funext t
    set z := unitCircleParam t with hz
    have hz1 : ‖z‖ = 1 := norm_unitCircleParam t
    have hzne : (1 : ℂ) - r * z ≠ 0 := hne z (by simp [hz1])
    have hrz : ‖(1 : ℂ) - r * z‖ ≠ 0 := norm_ne_zero_iff.mpr hzne
    have hb := norm_blaschke_eq_one (a := r) (z := z) (by rw [hrn]; exact hsq1) hz1
    rw [show conj r = r from Complex.conj_ofReal _, norm_div, mul_comm r z] at hb
    have hzr : ‖z - r‖ = ‖(1 : ℂ) - r * z‖ := by
      rw [mul_comm r z]
      have hne' : ‖(1 : ℂ) - z * r‖ ≠ 0 := by rwa [mul_comm z r]
      field_simp at hb
      exact hb
    simp only [eval_comp, eval_pow, eval_sub, eval_C, eval_mul, eval_X, eval_one]
    have hq' : (q : ℂ) - r * z = r * (r - z) := by
      rw [mul_sub, ← pow_two, hr, ← Complex.ofReal_pow, hsq2]
    rw [hq', norm_div, norm_div, norm_pow, norm_pow, norm_mul, hrn, norm_sub_rev r z, hzr,
      norm_one]
    have hpos : 0 < ‖(1 : ℂ) - r * z‖ := norm_pos_iff.mpr hzne
    field_simp
    rw [← hsq2]
    ring
  rw [h3, hF2] at h1
  convert h1 using 1
  · funext i
    rw [norm_mul, mul_pow, hrq]
  · ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.hasSum_sq_geomTail__sol := @SymBoolFunc.hasSum_sq_geomTail__sol
