-- Prove2me | solution 1 for SymBoolFunc.model_space_tail
-- status  : ACCEPTED   (prove)
-- author  : @Chengu Wang
-- created : 2026-12-12T20:52:52.259758+00:00
-- url     : https://prove2.me/submissions/cb9e63e9-f953-415b-bd35-c9493349089d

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
import Theorems.hex_cd.hex_56.Thm_SymBoolFunc_model_space_scale_bound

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

theorem kernel_ne_zero {a z : ℂ} (h : ‖a‖ * ‖z‖ < 1) : 1 - conj a * z ≠ 0 := by
  intro h0
  have : conj a * z = 1 := by linear_combination -h0
  have h1 := congrArg norm this
  rw [norm_mul, Complex.norm_conj, norm_one] at h1
  linarith

theorem eval_modelDen_ne {K : ℕ} {a : Fin K → ℂ} {r q : ℝ} (ha : ∀ j, ‖a j‖ ≤ q)
    (hrq : r * q < 1) {z : ℂ} (hz : ‖z‖ ≤ r) : (modelDen a).eval z ≠ 0 := by
  rw [modelDen, eval_prod]
  apply prod_ne_zero_iff.mpr
  intro j _
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X]
  apply kernel_ne_zero
  have hr : 0 ≤ r := (norm_nonneg z).trans hz
  have hq : 0 ≤ q := (norm_nonneg _).trans (ha j)
  calc ‖a j‖ * ‖z‖ ≤ q * r := mul_le_mul (ha j) hz (norm_nonneg _) hq
    _ < 1 := by linarith

/-- Lemma `lem:model-space-tail`. For `a_j` with `|a_j| ≤ q`, `1/4 ≤ q < 1`, and `f = ρ₁/𝒟₁`
with `deg ρ₁ < K`: `∑_j |[z^j]f|² q^{-j} ≤ 16^K ‖f‖₂²` and
`∑_{j ≥ L} |[z^j]f|² ≤ 16^K q^L ‖f‖₂²`. (The manuscript assumes `K ≥ 1` and distinct `a_j`; neither
is needed.) -/
theorem model_space_tail__sol {K : ℕ} {q : ℝ} (hq : 1 / 4 ≤ q) (hq1 : q < 1)
    (a : Fin K → ℂ) (haq : ∀ j, ‖a j‖ ≤ q) (ρ₁ : ℂ[X]) (hρ : ρ₁.degree < K) :
    Summable (fun j ↦ ‖rationalCoeff ρ₁ (modelDen a) j‖ ^ 2 * q⁻¹ ^ j) ∧
      Summable (fun j ↦ ‖rationalCoeff ρ₁ (modelDen a) j‖ ^ 2) ∧
      ∑' j, ‖rationalCoeff ρ₁ (modelDen a) j‖ ^ 2 * q⁻¹ ^ j ≤
        16 ^ K * ∑' j, ‖rationalCoeff ρ₁ (modelDen a) j‖ ^ 2 ∧
      ∀ L : ℕ, ∑' j, ‖rationalCoeff ρ₁ (modelDen a) (j + L)‖ ^ 2 ≤
        16 ^ K * q ^ L * ∑' j, ‖rationalCoeff ρ₁ (modelDen a) j‖ ^ 2 := by
  set ϱ := (Real.sqrt q)⁻¹ with hϱ
  set D := modelDen a with hDdef
  have hq0 : 0 < q := by linarith
  have hs0 : 0 < Real.sqrt q := Real.sqrt_pos.mpr hq0
  have hss : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq0.le
  have hs1 : Real.sqrt q < 1 := by nlinarith
  have hϱ0 : 0 < ϱ := inv_pos.mpr hs0
  have hϱsq : ϱ ^ 2 = q⁻¹ := by rw [hϱ, inv_pow, sq, hss]
  have hϱq : ϱ * q < 1 := by
    have : ϱ * q = Real.sqrt q := by
      calc ϱ * q = ϱ * (Real.sqrt q * Real.sqrt q) := by rw [hss]
        _ = Real.sqrt q := by rw [hϱ]; field_simp
    rw [this]; exact hs1
  have hϱ1 : 1 ≤ ϱ := by rw [hϱ]; exact (one_le_inv₀ hs0).mpr hs1.le
  have hD1 : ∀ z ∈ closedBall (0 : ℂ) 1, D.eval z ≠ 0 := fun z hz ↦
    eval_modelDen_ne haq (r := 1) (by linarith) (by simpa using hz)
  have hDϱ : ∀ z ∈ closedBall (0 : ℂ) 1, (D.comp (C (ϱ : ℂ) * X)).eval z ≠ 0 := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    rw [eval_comp]
    simp only [eval_mul, eval_C, eval_X]
    apply eval_modelDen_ne haq hϱq
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hϱ0.le]
    nlinarith
  have hD0 : D.coeff 0 ≠ 0 := by rw [coeff_zero_eq_eval_zero]; exact hD1 0 (by simp)
  have hs1' := hasSum_sq_rationalCoeff (N := ρ₁) hD1
  have hs2 := hasSum_sq_rationalCoeff (N := ρ₁.comp (C (ϱ : ℂ) * X)) hDϱ
  simp only [rationalCoeff_comp_scale ρ₁ D hD0, norm_mul, norm_pow, Complex.norm_real,
    Real.norm_of_nonneg hϱ0.le] at hs2
  have hs2' : HasSum (fun j ↦ ‖rationalCoeff ρ₁ D j‖ ^ 2 * q⁻¹ ^ j)
      (circleNormSq (fun z ↦ ρ₁.eval ((ϱ : ℂ) * z) / D.eval ((ϱ : ℂ) * z))) := by
    have e : circleNormSq (fun z ↦ (ρ₁.comp (C (ϱ : ℂ) * X)).eval z /
        (D.comp (C (ϱ : ℂ) * X)).eval z) =
        circleNormSq (fun z ↦ ρ₁.eval ((ϱ : ℂ) * z) / D.eval ((ϱ : ℂ) * z)) := by
      congr 1; funext z; simp [eval_comp]
    rw [← e]
    convert hs2 using 1
    funext j
    rw [mul_pow, ← pow_mul, mul_comm j 2, pow_mul, hϱsq]; ring
  have hbound := model_space_scale_bound hq hq1 K a haq ρ₁ hρ
  have hnn : 0 ≤ circleNormSq (fun z ↦ ρ₁.eval z / D.eval z) :=
    integral_nonneg fun t ↦ sq_nonneg _
  have hK16 : 4 / 15 * ((16 : ℝ) ^ K - 1) ≤ 16 ^ K := by
    have : (1 : ℝ) ≤ 16 ^ K := one_le_pow₀ (by norm_num); nlinarith
  have hmain : ∑' j, ‖rationalCoeff ρ₁ D j‖ ^ 2 * q⁻¹ ^ j ≤
      16 ^ K * ∑' j, ‖rationalCoeff ρ₁ D j‖ ^ 2 := by
    rw [hs2'.tsum_eq, hs1'.tsum_eq]
    exact hbound.trans (mul_le_mul_of_nonneg_right hK16 hnn)
  refine ⟨hs2'.summable, hs1'.summable, hmain, fun L ↦ ?_⟩
  have hsumL : Summable (fun j ↦ ‖rationalCoeff ρ₁ D (j + L)‖ ^ 2 * q⁻¹ ^ (j + L)) :=
    (summable_nat_add_iff L).mpr hs2'.summable
  have hqL : 0 < q ^ L := pow_pos hq0 L
  calc ∑' j, ‖rationalCoeff ρ₁ D (j + L)‖ ^ 2 ≤
        ∑' j, q ^ L * (‖rationalCoeff ρ₁ D (j + L)‖ ^ 2 * q⁻¹ ^ (j + L)) := by
        refine Summable.tsum_le_tsum (fun j ↦ ?_) ((summable_nat_add_iff L).mpr hs1'.summable)
          (hsumL.mul_left _)
        have h1 : q ^ L * q⁻¹ ^ (j + L) = q⁻¹ ^ j := by
          simp only [pow_add, inv_pow]; field_simp
        have h2 : (1 : ℝ) ≤ q⁻¹ ^ j := one_le_pow₀ ((one_le_inv₀ hq0).mpr hq1.le)
        calc ‖rationalCoeff ρ₁ D (j + L)‖ ^ 2 ≤ ‖rationalCoeff ρ₁ D (j + L)‖ ^ 2 * q⁻¹ ^ j :=
              le_mul_of_one_le_right (sq_nonneg _) h2
          _ = _ := by rw [← h1]; ring
    _ = q ^ L * ∑' j, ‖rationalCoeff ρ₁ D (j + L)‖ ^ 2 * q⁻¹ ^ (j + L) := tsum_mul_left
    _ ≤ q ^ L * ∑' j, ‖rationalCoeff ρ₁ D j‖ ^ 2 * q⁻¹ ^ j := by
        refine mul_le_mul_of_nonneg_left ?_ hqL.le
        rw [← hs2'.summable.sum_add_tsum_nat_add L]
        exact le_add_of_nonneg_left (sum_nonneg fun j _ ↦ by positivity)
    _ ≤ q ^ L * (16 ^ K * ∑' j, ‖rationalCoeff ρ₁ D j‖ ^ 2) := by gcongr
    _ = _ := by ring

end SymBoolFunc

end

theorem solution : type_of% @SymBoolFunc.model_space_tail__sol := @SymBoolFunc.model_space_tail__sol
