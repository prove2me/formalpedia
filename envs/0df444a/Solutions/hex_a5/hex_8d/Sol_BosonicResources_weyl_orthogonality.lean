-- Prove2me | solution 1 for BosonicResources.weyl_orthogonality
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T07:55:07.083795+00:00
-- url     : https://prove2.me/submissions/4c5756c0-1b0e-491a-9db7-85a987da2aff

import Mathlib
import Definitions.hex_04.hex_a3.Def_QAlgorithms_Papers_Independent_Support50_P14

open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open QAlgorithms.Papers.Independent.Support50.P14 (oscillatorWeylKernel)

open MeasureTheory

open QAlgorithms.Papers.Independent.Dependency50.P39 (displacementMatrix)
open Finset (range)

/-!
# `weyl_orthogonality`

Orthogonality relations of the Fock matrix elements of the Weyl operators,
`∫_{ℝ²ⁿ} W(ξ)_{uv} conj(W(ξ)_{u'v'}) dξ = (2π)ⁿ δ_{uu'} δ_{vv'}`.

Route.  One mode, `z = (−ξ_p + i ξ_q)/√2`, `p = (ξ_q, ξ_p) ∈ ℝ²`.

* **Gaussian moments** (`J_diag`, `G_integral`): `∫ z^a z̄^b e^{-|z|²} dξ_q dξ_p = 2π a! δ_{ab}`.
  With `w = x + i y` and `J m k a b = ∫ w^m w̄^k e^{-|w|²/2 + a w + b w̄} dx dy` one has
  `J 0 0 a b = 2π e^{2ab}` (`J_zero_zero`), `∂_a J m k = J (m+1) k`, `∂_b J m k = J m (k+1)`
  (differentiation under the integral sign), hence `J 0 k = 2π e^{2ab} (2a)^k` (`J_zero_left`) and the
  ladder recursion `J (m+1) k = 2b J m k + 2k J m (k-1)` (`J_row`); at `a = b = 0` this gives
  `J m k 0 0 = 2π 2^m m! δ_{mk}`.  (This block is copied from our proof of `coherent_weyl_integral`.)
* **Expansion** (`disp_mul_star`, `modeFn_eq`): with `cf m k j = (−1)^{k−j} / (j! (m−j)! (k−j)!)`,
  `D(z)_{mk} conj(D(z)_{m'k'}) = √(m! k! m'! k'!) ∑_{j ≤ min m k} ∑_{j' ≤ min m' k'}
  cf m k j · cf m' k' j' · z^{m−j+k'−j'} z̄^{k−j+m'−j'} e^{-|z|²}`,
  a finite combination of weighted monomials.  Integrating term by term gives
  `2π √(m! k! m'! k'!) · Sc m k m' k'`, where `M a b = a! δ_{ab}` and
  `Sc m k m' k' = ∑_{j,j'} cf m k j · cf m' k' j' · M (m−j+k'−j') (k−j+m'−j')`.
* **Combinatorics** (`binom_alt`, `core`, `Sc_le`, `Sc_symm`, `Sc_eq`): for `p ≤ m`,
  `∑_j cf m k j · M (m−j+q) (k−j+p) = (−1)^k δ_{pm} δ_{qk}`: the sum vanishes termwise unless
  `m + q = k + p`, and then, with `i = k − j`, it is `(q!/k!) ∑_{i ≤ k} (−1)^i C(k, i) C(p+i, q)`, the
  `k`-th finite difference of the polynomial `x ↦ C(p+x, q)` of degree `q ≤ k`, i.e. `(−1)^k δ_{qk}`.
  So for `m' ≤ m` only the term `j' = 0` of the sum over `j'` survives,
  `Sc m k m' k' = δ_{mm'} δ_{kk'} / (m! k!)`, and the case `m ≤ m'` follows from the symmetry
  `(m, k, j) ↔ (m', k', j')` of the double sum.
* **One mode** (`modeFn_integral`): `∫ D(z)_{mk} conj(D(z)_{m'k'}) dξ_q dξ_p = 2π δ_{mm'} δ_{kk'}`.
* **`n` modes** (`solution`): regroup `ℝ^{n × 2} ≃ (ℝ²)ⁿ` (`modeEquiv`, measure preserving) and use that
  the integral of a product of functions of separate variables is the product of the integrals.
-/

noncomputable section

/-! ### Gaussian moments via a parametric integral -/

/-- `w = x + i y`. -/
private def zz (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) + Complex.I * (p.2 : ℂ)

/-- `w̄ = x - i y`. -/
private def zb (p : ℝ × ℝ) : ℂ := (p.1 : ℂ) - Complex.I * (p.2 : ℂ)

/-- The integrand `w^m w̄^k e^{-(x²+y²)/2 + a w + b w̄}`. -/
private def FJ (m k : ℕ) (a b : ℂ) (p : ℝ × ℝ) : ℂ :=
  zz p ^ m * zb p ^ k *
    Complex.exp (-(((p.1 ^ 2 + p.2 ^ 2 : ℝ)) : ℂ) / 2 + a * zz p + b * zb p)

private def J (m k : ℕ) (a b : ℂ) : ℂ := ∫ p : ℝ × ℝ, FJ m k a b p

private lemma zz_norm_sq (p : ℝ × ℝ) : ‖zz p‖ ^ 2 = p.1 ^ 2 + p.2 ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp [zz]
  ring

private lemma zb_eq_conj (p : ℝ × ℝ) : zb p = (starRingEnd ℂ) (zz p) := by
  simp [zz, zb, sub_eq_add_neg]

private lemma zb_norm (p : ℝ × ℝ) : ‖zb p‖ = ‖zz p‖ := by
  rw [zb_eq_conj, RCLike.norm_conj]

private lemma real_bound (N : ℕ) (c r : ℝ) (hr : 0 ≤ r) :
    r ^ N * Real.exp (-(r ^ 2) / 2 + c * r) ≤
      Real.exp ((c + N) ^ 2) * Real.exp (-(r ^ 2) / 4) := by
  have h1 : r ^ N ≤ Real.exp (N * r) := by
    rw [Real.exp_nat_mul]
    exact pow_le_pow_left₀ hr (by linarith [Real.add_one_le_exp r]) N
  calc r ^ N * Real.exp (-(r ^ 2) / 2 + c * r)
      ≤ Real.exp (N * r) * Real.exp (-(r ^ 2) / 2 + c * r) := by gcongr
    _ = Real.exp (N * r + (-(r ^ 2) / 2 + c * r)) := (Real.exp_add _ _).symm
    _ ≤ Real.exp ((c + N) ^ 2 + -(r ^ 2) / 4) := by
        apply Real.exp_le_exp.mpr
        nlinarith [sq_nonneg (c + N - r / 2)]
    _ = _ := by rw [Real.exp_add]

private lemma FJ_norm_le (m k : ℕ) (a b : ℂ) (p : ℝ × ℝ) :
    ‖FJ m k a b p‖ ≤ Real.exp ((‖a‖ + ‖b‖ + (m + k : ℕ)) ^ 2) *
      (Real.exp (-(1 / 4) * p.1 ^ 2) * Real.exp (-(1 / 4) * p.2 ^ 2)) := by
  have hr : 0 ≤ ‖zz p‖ := norm_nonneg _
  have hsq := zz_norm_sq p
  unfold FJ
  rw [norm_mul, norm_mul, norm_pow, norm_pow, zb_norm, Complex.norm_exp, ← pow_add]
  have hre : (-(((p.1 ^ 2 + p.2 ^ 2 : ℝ)) : ℂ) / 2 + a * zz p + b * zb p).re ≤
      -(‖zz p‖ ^ 2) / 2 + (‖a‖ + ‖b‖) * ‖zz p‖ := by
    have h1 : (a * zz p).re ≤ ‖a‖ * ‖zz p‖ := by
      rw [← norm_mul]; exact Complex.re_le_norm _
    have h2 : (b * zb p).re ≤ ‖b‖ * ‖zz p‖ := by
      rw [← zb_norm, ← norm_mul]; exact Complex.re_le_norm _
    have h3 : (-(((p.1 ^ 2 + p.2 ^ 2 : ℝ)) : ℂ) / 2).re = -(‖zz p‖ ^ 2) / 2 := by
      rw [hsq]
      have : (-(((p.1 ^ 2 + p.2 ^ 2 : ℝ)) : ℂ) / 2) = ((-(p.1 ^ 2 + p.2 ^ 2) / 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re]
    rw [Complex.add_re, Complex.add_re, h3]; linarith
  calc ‖zz p‖ ^ (m + k) * Real.exp (-(((p.1 ^ 2 + p.2 ^ 2 : ℝ)) : ℂ) / 2 + a * zz p + b * zb p).re
      ≤ ‖zz p‖ ^ (m + k) * Real.exp (-(‖zz p‖ ^ 2) / 2 + (‖a‖ + ‖b‖) * ‖zz p‖) := by gcongr
    _ ≤ _ := by
      have hg : Real.exp (-(1 / 4) * p.1 ^ 2) * Real.exp (-(1 / 4) * p.2 ^ 2) =
          Real.exp (-(‖zz p‖ ^ 2) / 4) := by
        rw [← Real.exp_add, hsq]; congr 1; ring
      rw [hg]
      exact real_bound (m + k) (‖a‖ + ‖b‖) ‖zz p‖ hr

private lemma zz_continuous : Continuous zz := by
  unfold zz; fun_prop

private lemma zb_continuous : Continuous zb := by
  unfold zb; fun_prop

private lemma FJ_continuous (m k : ℕ) (a b : ℂ) : Continuous (FJ m k a b) := by
  have h1 := zz_continuous
  have h2 := zb_continuous
  unfold FJ
  fun_prop

private lemma gauss_integrable :
    Integrable (fun p : ℝ × ℝ => Real.exp (-(1 / 4) * p.1 ^ 2) * Real.exp (-(1 / 4) * p.2 ^ 2)) :=
  Integrable.mul_prod (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4))
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 1 / 4))

private lemma FJ_integrable (m k : ℕ) (a b : ℂ) : Integrable (FJ m k a b) := by
  refine Integrable.mono' (gauss_integrable.const_mul (Real.exp ((‖a‖ + ‖b‖ + (m + k : ℕ)) ^ 2)))
    (FJ_continuous m k a b).aestronglyMeasurable ?_
  exact Filter.Eventually.of_forall fun p => FJ_norm_le m k a b p

private lemma FJ_hasDerivAt_a (m k : ℕ) (a b : ℂ) (p : ℝ × ℝ) :
    HasDerivAt (fun a => FJ m k a b p) (FJ (m + 1) k a b p) a := by
  unfold FJ
  have h : HasDerivAt
      (fun a : ℂ => -(((p.1 ^ 2 + p.2 ^ 2 : ℝ)) : ℂ) / 2 + a * zz p + b * zb p) (zz p) a := by
    have := (((hasDerivAt_id a).mul_const (zz p)).const_add
      (-(((p.1 ^ 2 + p.2 ^ 2 : ℝ)) : ℂ) / 2)).add_const (b * zb p)
    simpa using this
  refine ((h.cexp).const_mul (zz p ^ m * zb p ^ k)).congr_deriv ?_
  ring

private lemma FJ_hasDerivAt_b (m k : ℕ) (a b : ℂ) (p : ℝ × ℝ) :
    HasDerivAt (fun b => FJ m k a b p) (FJ m (k + 1) a b p) b := by
  unfold FJ
  have h : HasDerivAt
      (fun b : ℂ => -(((p.1 ^ 2 + p.2 ^ 2 : ℝ)) : ℂ) / 2 + a * zz p + b * zb p) (zb p) b := by
    have := ((hasDerivAt_id b).mul_const (zb p)).const_add
      (-(((p.1 ^ 2 + p.2 ^ 2 : ℝ)) : ℂ) / 2 + a * zz p)
    simpa using this
  refine ((h.cexp).const_mul (zz p ^ m * zb p ^ k)).congr_deriv ?_
  ring

private lemma ball_norm_le {a x : ℂ} (hx : x ∈ Metric.ball a 1) : ‖x‖ ≤ ‖a‖ + 1 := by
  have h1 : ‖x - a‖ < 1 := by simpa [dist_eq_norm] using hx
  have h2 : ‖x‖ ≤ ‖a‖ + ‖x - a‖ := norm_le_norm_add_norm_sub' x a
  linarith

private lemma J_hasDerivAt_a (m k : ℕ) (a b : ℂ) :
    HasDerivAt (fun a => J m k a b) (J (m + 1) k a b) a := by
  unfold J
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (ℝ × ℝ)))
    (F := fun a p => FJ m k a b p) (F' := fun a p => FJ (m + 1) k a b p) (x₀ := a)
    (s := Metric.ball a 1)
    (bound := fun p => Real.exp ((‖a‖ + 1 + ‖b‖ + (m + 1 + k : ℕ)) ^ 2) *
      (Real.exp (-(1 / 4) * p.1 ^ 2) * Real.exp (-(1 / 4) * p.2 ^ 2)))
    (Metric.ball_mem_nhds a one_pos)
    (Filter.Eventually.of_forall fun x => (FJ_continuous m k x b).aestronglyMeasurable)
    (FJ_integrable m k a b)
    (FJ_continuous (m + 1) k a b).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p x hx => ?_)
    (gauss_integrable.const_mul _)
    (Filter.Eventually.of_forall fun p x hx => FJ_hasDerivAt_a m k x b p)).2
  refine (FJ_norm_le (m + 1) k x b p).trans ?_
  have := ball_norm_le hx
  gcongr

private lemma J_hasDerivAt_b (m k : ℕ) (a b : ℂ) :
    HasDerivAt (fun b => J m k a b) (J m (k + 1) a b) b := by
  unfold J
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := (volume : Measure (ℝ × ℝ)))
    (F := fun b p => FJ m k a b p) (F' := fun b p => FJ m (k + 1) a b p) (x₀ := b)
    (s := Metric.ball b 1)
    (bound := fun p => Real.exp ((‖a‖ + (‖b‖ + 1) + (m + (k + 1) : ℕ)) ^ 2) *
      (Real.exp (-(1 / 4) * p.1 ^ 2) * Real.exp (-(1 / 4) * p.2 ^ 2)))
    (Metric.ball_mem_nhds b one_pos)
    (Filter.Eventually.of_forall fun x => (FJ_continuous m k a x).aestronglyMeasurable)
    (FJ_integrable m k a b)
    (FJ_continuous m (k + 1) a b).aestronglyMeasurable
    (Filter.Eventually.of_forall fun p x hx => ?_)
    (gauss_integrable.const_mul _)
    (Filter.Eventually.of_forall fun p x hx => FJ_hasDerivAt_b m k a x p)).2
  refine (FJ_norm_le m (k + 1) a x p).trans ?_
  have := ball_norm_le hx
  gcongr

private lemma J_zero_zero (a b : ℂ) : J 0 0 a b = 2 * Real.pi * Complex.exp (2 * a * b) := by
  unfold J
  have hF : ∀ p : ℝ × ℝ, FJ 0 0 a b p =
      Complex.exp ((-(1 / 2) : ℂ) * (p.1 : ℂ) ^ 2 + (a + b) * (p.1 : ℂ) + 0) *
        Complex.exp ((-(1 / 2) : ℂ) * (p.2 : ℂ) ^ 2 + (Complex.I * (a - b)) * (p.2 : ℂ) + 0) := by
    intro p
    unfold FJ zz zb
    rw [← Complex.exp_add]
    simp only [pow_zero, one_mul]
    congr 1
    push_cast
    ring
  simp_rw [hF]
  have hre : ((-(1 / 2) : ℂ)).re < 0 := by norm_num
  have := integral_prod_mul (μ := (volume : Measure ℝ)) (ν := (volume : Measure ℝ))
    (fun x : ℝ => Complex.exp ((-(1 / 2) : ℂ) * (x : ℂ) ^ 2 + (a + b) * (x : ℂ) + 0))
    (fun y : ℝ => Complex.exp ((-(1 / 2) : ℂ) * (y : ℂ) ^ 2 + (Complex.I * (a - b)) * (y : ℂ) + 0))
  rw [Measure.volume_eq_prod, this, integral_cexp_quadratic hre, integral_cexp_quadratic hre]
  have h2 : ((Real.pi : ℂ) / -(-(1 / 2) : ℂ)) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) / -(-(1 / 2) : ℂ)) ^ (1 / 2 : ℂ) = 2 * Real.pi := by
    have hne : ((Real.pi : ℂ) / -(-(1 / 2) : ℂ)) ≠ 0 := by
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
      simp [this]
    rw [← Complex.cpow_add _ _ hne]
    norm_num
    ring
  calc _ = (((Real.pi : ℂ) / -(-(1 / 2) : ℂ)) ^ (1 / 2 : ℂ) *
      ((Real.pi : ℂ) / -(-(1 / 2) : ℂ)) ^ (1 / 2 : ℂ)) *
      (Complex.exp (0 - (a + b) ^ 2 / (4 * (-(1 / 2) : ℂ))) *
        Complex.exp (0 - (Complex.I * (a - b)) ^ 2 / (4 * (-(1 / 2) : ℂ)))) := by ring
    _ = _ := by
      rw [h2, ← Complex.exp_add]
      congr 2
      have hI : Complex.I ^ 2 = -1 := Complex.I_sq
      linear_combination ((a - b) ^ 2 / 2) * hI

private lemma J_zero_left (k : ℕ) : ∀ a b : ℂ,
    J 0 k a b = 2 * Real.pi * Complex.exp (2 * a * b) * (2 * a) ^ k := by
  induction k with
  | zero => intro a b; rw [J_zero_zero]; simp
  | succ k ih =>
    intro a b
    have h1 := J_hasDerivAt_b 0 k a b
    have h3 : (fun b => J 0 k a b) =
        fun b => 2 * Real.pi * Complex.exp (2 * a * b) * (2 * a) ^ k := funext (ih a)
    rw [h3] at h1
    have h2 : HasDerivAt (fun b : ℂ => 2 * Real.pi * Complex.exp (2 * a * b) * (2 * a) ^ k)
        (2 * Real.pi * (Complex.exp (2 * a * b) * (2 * a * 1)) * (2 * a) ^ k) b :=
      ((((hasDerivAt_id b).const_mul (2 * a)).cexp).const_mul (2 * (Real.pi : ℂ))).mul_const _
    rw [h1.unique h2]
    ring

private lemma J_row (m : ℕ) : ∀ (k : ℕ) (a b : ℂ),
    J (m + 1) k a b = 2 * b * J m k a b + 2 * k * J m (k - 1) a b := by
  induction m with
  | zero =>
    intro k a b
    have h1 := J_hasDerivAt_a 0 k a b
    have h3 : (fun a => J 0 k a b) =
        fun a => 2 * Real.pi * Complex.exp (2 * a * b) * (2 * a) ^ k :=
      funext fun a => J_zero_left k a b
    rw [h3] at h1
    have hA : HasDerivAt (fun a : ℂ => 2 * a * b) (2 * b) a := by
      have := ((hasDerivAt_id a).const_mul (2 : ℂ)).mul_const b
      simpa using this
    have hB : HasDerivAt (fun a : ℂ => (2 * a) ^ k) ((k : ℂ) * (2 * a) ^ (k - 1) * 2) a := by
      have := ((hasDerivAt_id a).const_mul (2 : ℂ)).fun_pow k
      simpa using this
    have h2 := ((hA.cexp).const_mul (2 * (Real.pi : ℂ))).mul hB
    rw [h1.unique h2, J_zero_left, J_zero_left]
    ring
  | succ m ih =>
    intro k a b
    have h1 := J_hasDerivAt_a (m + 1) k a b
    have h3 : (fun a => J (m + 1) k a b) =
        fun a => 2 * b * J m k a b + 2 * k * J m (k - 1) a b := funext fun a => ih k a b
    rw [h3] at h1
    have h2 : HasDerivAt (fun a => 2 * b * J m k a b + 2 * k * J m (k - 1) a b)
        (2 * b * J (m + 1) k a b + 2 * k * J (m + 1) (k - 1) a b) a :=
      ((J_hasDerivAt_a m k a b).const_mul (2 * b)).add
        ((J_hasDerivAt_a m (k - 1) a b).const_mul (2 * (k : ℂ)))
    exact h1.unique h2

/-- Diagonal Gaussian moments: `∫ w^m w̄^k e^{-|w|²/2} = 2π 2^m m! δ_{mk}`. -/
private lemma J_diag (m : ℕ) : ∀ k : ℕ,
    J m k 0 0 = if m = k then 2 * Real.pi * 2 ^ m * (m.factorial : ℂ) else 0 := by
  induction m with
  | zero =>
    intro k
    rw [J_zero_left]
    cases k with
    | zero => simp
    | succ k => simp
  | succ m ih =>
    intro k
    rw [J_row]
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.add_sub_cancel, ih k]
      by_cases h : m = k
      · subst h
        simp only [if_true, Nat.factorial_succ]
        push_cast
        ring
      · rw [if_neg h, if_neg (by omega)]
        simp

/-! ### The weighted monomials in the mode amplitude -/

/-- The complex amplitude `z = (−ξ_p + i ξ_q)/√2` of one mode, at `p = (ξ_q, ξ_p)`. -/
private def zc (p : ℝ × ℝ) : ℂ :=
  (-(p.2 : ℂ) + Complex.I * (p.1 : ℂ)) / (Real.sqrt 2 : ℂ)

private lemma zc_eq (p : ℝ × ℝ) : zc p = Complex.I / (Real.sqrt 2 : ℂ) * zz p := by
  unfold zc zz
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  linear_combination (-(p.2 : ℂ) / (Real.sqrt 2 : ℂ)) * hI

private lemma star_zc_eq (p : ℝ × ℝ) : star (zc p) = -Complex.I / (Real.sqrt 2 : ℂ) * zb p := by
  rw [zc_eq, zb_eq_conj, Complex.star_def, map_mul, map_div₀, Complex.conj_I, Complex.conj_ofReal]

private lemma sqrt_two_mul_self : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
  rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
  norm_num

private lemma sqrt_two_ne_zero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  intro h
  have := sqrt_two_mul_self
  rw [h] at this
  norm_num at this

private lemma normSq_zc (p : ℝ × ℝ) : Complex.normSq (zc p) = (p.1 ^ 2 + p.2 ^ 2) / 2 := by
  unfold zc
  rw [map_div₀, Complex.normSq_ofReal, Real.mul_self_sqrt (by norm_num)]
  congr 1
  rw [Complex.normSq_apply]
  simp
  ring

/-- The weighted monomial `z^a z̄^b e^{-|z|²}`. -/
private def G (a b : ℕ) (p : ℝ × ℝ) : ℂ :=
  zc p ^ a * star (zc p) ^ b * ((Real.exp (-Complex.normSq (zc p)) : ℝ) : ℂ)

private lemma G_eq (a b : ℕ) (p : ℝ × ℝ) :
    G a b p = (Complex.I / (Real.sqrt 2 : ℂ)) ^ a * (-Complex.I / (Real.sqrt 2 : ℂ)) ^ b *
      FJ a b 0 0 p := by
  have hexp : ((Real.exp (-Complex.normSq (zc p)) : ℝ) : ℂ) =
      Complex.exp (-(((p.1 ^ 2 + p.2 ^ 2 : ℝ)) : ℂ) / 2 + 0 * zz p + 0 * zb p) := by
    rw [normSq_zc, Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  unfold G FJ
  rw [hexp, star_zc_eq, zc_eq, mul_pow, mul_pow]
  ring

private lemma G_integrable (a b : ℕ) : Integrable (G a b) := by
  have h : G a b = fun p => (Complex.I / (Real.sqrt 2 : ℂ)) ^ a *
      (-Complex.I / (Real.sqrt 2 : ℂ)) ^ b * FJ a b 0 0 p := funext (G_eq a b)
  rw [h]
  exact (FJ_integrable a b 0 0).const_mul _

/-- Gaussian moments in the mode amplitude: `∫ z^a z̄^b e^{-|z|²} dξ_q dξ_p = 2π a! δ_{ab}`. -/
private lemma G_integral (a b : ℕ) :
    ∫ p : ℝ × ℝ, G a b p = if a = b then 2 * Real.pi * (a.factorial : ℂ) else 0 := by
  simp_rw [G_eq]
  rw [integral_const_mul]
  change _ * J a b 0 0 = _
  rw [J_diag]
  by_cases h : a = b
  · subst h
    rw [if_pos rfl, if_pos rfl, ← mul_pow]
    have h1 : Complex.I / (Real.sqrt 2 : ℂ) * (-Complex.I / (Real.sqrt 2 : ℂ)) = 1 / 2 := by
      have hs := sqrt_two_mul_self
      have hs0 := sqrt_two_ne_zero
      have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
      field_simp
      linear_combination (-2 : ℂ) * hI - hs
    rw [h1]
    have h2 : ((1 : ℂ) / 2) ^ a * (2 : ℂ) ^ a = 1 := by
      rw [← mul_pow]; norm_num
    linear_combination (2 * Real.pi * (a.factorial : ℂ)) * h2
  · rw [if_neg h, if_neg h, mul_zero]

/-! ### The combinatorial identity -/

/-- `k`-th forward difference of `x ↦ C(x, q)` for `q ≤ k`. -/
private lemma fd_choose (q k : ℕ) (hq : q ≤ k) (x : ℕ) :
    ((fwdDiff (1 : ℕ))^[k] (fun x : ℕ => (x.choose q : ℤ))) x = if q = k then 1 else 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hq
  cases d with
  | zero =>
    have := fwdDiff_iter_choose 0 q
    simp only [add_zero] at this ⊢
    rw [this]
    simp
  | succ e =>
    have h1 : q + (e + 1) = e + (1 + q) := by ring
    have h2 := fwdDiff_iter_choose 0 q
    simp only [add_zero] at h2
    rw [if_neg (by omega), h1, Function.iterate_add_apply, Function.iterate_add_apply, h2]
    simp only [Nat.choose_zero_right, Nat.cast_one, Function.iterate_one, fwdDiff_const]
    rw [fwdDiff_iter_eq_sum_shift]
    simp

/-- Alternating binomial sum against a binomial polynomial of degree `q ≤ k`. -/
private lemma binom_alt (k p q : ℕ) (hq : q ≤ k) :
    ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i * (k.choose i : ℤ) * ((p + i).choose q : ℤ) =
      if q = k then (-1) ^ k else 0 := by
  have h := fwdDiff_iter_eq_sum_shift (1 : ℕ) (fun x : ℕ => (x.choose q : ℤ)) k p
  rw [fd_choose q k hq p] at h
  have h2 : ∑ i ∈ range (k + 1), (-1 : ℤ) ^ i * (k.choose i : ℤ) * ((p + i).choose q : ℤ) =
      (-1) ^ k * ∑ i ∈ range (k + 1), ((-1 : ℤ) ^ (k - i) * (k.choose i : ℤ)) •
        (((p + i • 1).choose q : ℕ) : ℤ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' : i ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hs : (-1 : ℤ) ^ i = (-1) ^ k * (-1) ^ (k - i) := by
      rw [← pow_add]
      have : k + (k - i) = i + 2 * (k - i) := by omega
      rw [this, pow_add, pow_mul]
      simp
    rw [hs]
    simp only [smul_eq_mul, mul_one]
    ring
  rw [h2, ← h]
  split_ifs <;> simp

/-- The (normalised) Gaussian moment functional `M a b = a! δ_{ab}`. -/
private def Mm (a b : ℕ) : ℂ := if a = b then (a.factorial : ℂ) else 0

/-- The coefficient of `z^(m-j) z̄^(k-j)` in the finite sum defining `displacementMatrix z m k`
(including the sign of `(-z̄)^(k-j)`):
`D(z)_{mk} = e^{-|z|²/2} √(m! k!) ∑_{j ≤ min m k} cf m k j · z^(m-j) z̄^(k-j)`. -/
private def cf (m k j : ℕ) : ℂ :=
  (-1) ^ (k - j) / ((j.factorial : ℂ) * ((m - j).factorial : ℂ) * ((k - j).factorial : ℂ))

/-- Single-sum identity (pairing the polynomial `∑_j cf m k j · z^(m-j) z̄^(k-j)` of `D(z)_{mk}` with the
monomial `z^q z̄^p`, `p ≤ m`): `∑_j cf m k j · M (m-j+q) (k-j+p) = (-1)^k δ_{pm} δ_{qk}`. -/
private lemma core (m k p q : ℕ) (hp : p ≤ m) :
    ∑ j ∈ range (min m k + 1), cf m k j * Mm (m - j + q) (k - j + p) =
      if p = m ∧ q = k then (-1) ^ k else 0 := by
  by_cases h : m + q = k + p
  · have hqk : q ≤ k := by omega
    have hterm : ∀ j ∈ range (min m k + 1),
        cf m k j * Mm (m - j + q) (k - j + p) =
        ((q.factorial : ℂ) / (k.factorial : ℂ)) *
          (((-1 : ℤ) ^ (k - j) * (k.choose (k - j) : ℤ) * ((p + (k - j)).choose q : ℤ) : ℤ) : ℂ) := by
      intro j hj
      have hj' : j ≤ min m k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjm : j ≤ m := le_trans hj' (min_le_left _ _)
      have hjk : j ≤ k := le_trans hj' (min_le_right _ _)
      obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hjk
      obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hjm
      have e1 : j + i - j = i := by omega
      have e2 : j + l - j = l := by omega
      have e3 : p + i = l + q := by omega
      rw [cf, Mm, if_pos (by omega), e1, e2, e3]
      have c1 : (((j + i).choose i : ℕ) : ℂ) * (j.factorial : ℂ) * (i.factorial : ℂ) =
          ((j + i).factorial : ℂ) := by
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial j i
      have c2 : (((l + q).choose q : ℕ) : ℂ) * (l.factorial : ℂ) * (q.factorial : ℂ) =
          ((l + q).factorial : ℂ) := by
        exact_mod_cast Nat.add_choose_mul_factorial_mul_factorial l q
      have f1 : ((j.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f2 : ((i.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f3 : ((l.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f4 : ((q.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      have f5 : (((j + i).factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      push_cast
      rw [← c2]
      field_simp
      rw [← c1]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Int.cast_sum]
    have hext : ∑ j ∈ range (min m k + 1),
        ((-1 : ℤ) ^ (k - j) * (k.choose (k - j) : ℤ) * ((p + (k - j)).choose q : ℤ)) =
        ∑ j ∈ range (k + 1),
          ((-1 : ℤ) ^ (k - j) * (k.choose (k - j) : ℤ) * ((p + (k - j)).choose q : ℤ)) := by
      refine Finset.sum_subset (Finset.range_subset_range.mpr (by omega)) fun j hj hj' => ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hjm : ¬ j < min m k + 1 := fun hlt => hj' (Finset.mem_range.mpr hlt)
      have hlt : p + (k - j) < q := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]
      simp
    have hrefl := Finset.sum_range_reflect
      (fun i : ℕ => (-1 : ℤ) ^ i * (k.choose i : ℤ) * ((p + i).choose q : ℤ)) (k + 1)
    simp only [Nat.add_sub_cancel] at hrefl
    rw [hext, hrefl, binom_alt k p q hqk]
    by_cases hq : q = k
    · subst hq
      have hpm : p = m := by omega
      subst hpm
      have f4 : ((q.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
      simp [f4]
    · rw [if_neg hq, if_neg (fun hh => hq hh.2)]
      simp
  · rw [if_neg (fun hh => h (by omega))]
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj' : j ≤ min m k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hjm : j ≤ m := le_trans hj' (min_le_left _ _)
    have hjk : j ≤ k := le_trans hj' (min_le_right _ _)
    rw [Mm, if_neg (by omega), mul_zero]

private lemma Mm_comm (a b : ℕ) : Mm a b = Mm b a := by
  unfold Mm
  by_cases h : a = b
  · subst h; rfl
  · rw [if_neg h, if_neg (fun h' => h h'.symm)]

/-- The double sum obtained by integrating the product of the two displacement-matrix polynomials
against the Gaussian weight (divided by `2π`). -/
private def Sc (m k m' k' : ℕ) : ℂ :=
  ∑ j ∈ range (min m k + 1), ∑ j' ∈ range (min m' k' + 1),
    cf m k j * cf m' k' j' * Mm (m - j + (k' - j')) (k - j + (m' - j'))

private lemma Sc_symm (m k m' k' : ℕ) : Sc m k m' k' = Sc m' k' m k := by
  unfold Sc
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j' _ => Finset.sum_congr rfl fun j _ => ?_
  rw [add_comm (m' - j') (k - j), add_comm (k' - j') (m - j),
    Mm_comm (k - j + (m' - j')) (m - j + (k' - j'))]
  ring

/-- For `m' ≤ m` only the term `j' = 0` of the sum over `j'` survives. -/
private lemma Sc_le (m k m' k' : ℕ) (hm : m' ≤ m) :
    Sc m k m' k' =
      if m = m' ∧ k = k' then 1 / ((m.factorial : ℂ) * (k.factorial : ℂ)) else 0 := by
  unfold Sc
  rw [Finset.sum_comm]
  have hinner : ∀ j' ∈ range (min m' k' + 1),
      ∑ j ∈ range (min m k + 1),
        cf m k j * cf m' k' j' * Mm (m - j + (k' - j')) (k - j + (m' - j')) =
      cf m' k' j' * (if m' - j' = m ∧ k' - j' = k then (-1) ^ k else 0) := by
    intro j' _
    rw [← core m k (m' - j') (k' - j') (by omega), Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [Finset.sum_congr rfl hinner]
  rcases Nat.lt_or_eq_of_le hm with hlt | heq
  · rw [if_neg (by omega)]
    refine Finset.sum_eq_zero fun j' _ => ?_
    rw [if_neg (by omega), mul_zero]
  · subst heq
    rw [Finset.sum_eq_single 0]
    · by_cases hk : k' = k
      · subst hk
        have hsq : ((-1 : ℂ) ^ k') * (-1) ^ k' = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; simp
        simp only [cf, Nat.sub_zero, Nat.factorial_zero, Nat.cast_one, one_mul, and_self, if_true]
        rw [div_mul_eq_mul_div, hsq]
      · rw [if_neg (fun h => hk h.2), if_neg (fun h => hk h.2.symm), mul_zero]
    · intro j' hj' hne
      have := Finset.mem_range.mp hj'
      rw [if_neg (by omega), mul_zero]
    · intro h
      exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h

private lemma Sc_eq (m k m' k' : ℕ) :
    Sc m k m' k' =
      if m = m' ∧ k = k' then 1 / ((m.factorial : ℂ) * (k.factorial : ℂ)) else 0 := by
  rcases le_total m' m with h | h
  · exact Sc_le m k m' k' h
  · rw [Sc_symm, Sc_le m' k' m k h]
    by_cases hh : m = m' ∧ k = k'
    · obtain ⟨rfl, rfl⟩ := hh
      simp
    · rw [if_neg hh, if_neg (fun h' => hh ⟨h'.1.symm, h'.2.symm⟩)]

/-! ### One mode -/

/-- The product `D(z)_{mk} conj(D(z)_{m'k'})` as a finite combination of weighted monomials. -/
private lemma disp_mul_star (z : ℂ) (m k m' k' : ℕ) :
    displacementMatrix z m k * star (displacementMatrix z m' k') =
      ((Real.sqrt ((m.factorial : ℝ) * (k.factorial : ℝ)) *
          Real.sqrt ((m'.factorial : ℝ) * (k'.factorial : ℝ)) : ℝ) : ℂ) *
        ∑ j ∈ range (min m k + 1), ∑ j' ∈ range (min m' k' + 1),
          cf m k j * cf m' k' j' *
            (z ^ (m - j + (k' - j')) * star z ^ (k - j + (m' - j')) *
              ((Real.exp (-Complex.normSq z) : ℝ) : ℂ)) := by
  unfold displacementMatrix
  have hstar : star (((Real.exp (-Complex.normSq z / 2) *
      Real.sqrt ((m'.factorial : ℝ) * (k'.factorial : ℝ)) : ℝ) : ℂ) *
      ∑ j' ∈ range (min m' k' + 1), z ^ (m' - j') * (-star z) ^ (k' - j') /
        ((j'.factorial : ℂ) * ((m' - j').factorial : ℂ) * ((k' - j').factorial : ℂ))) =
      ((Real.exp (-Complex.normSq z / 2) *
        Real.sqrt ((m'.factorial : ℝ) * (k'.factorial : ℝ)) : ℝ) : ℂ) *
      ∑ j' ∈ range (min m' k' + 1), star z ^ (m' - j') * (-z) ^ (k' - j') /
        ((j'.factorial : ℂ) * ((m' - j').factorial : ℂ) * ((k' - j').factorial : ℂ)) := by
    rw [star_mul', Complex.star_def, Complex.conj_ofReal, map_sum]
    congr 1
    refine Finset.sum_congr rfl fun j' _ => ?_
    rw [map_div₀, map_mul, map_mul, map_mul, map_pow, map_pow, map_neg, Complex.conj_conj,
      Complex.conj_natCast, Complex.conj_natCast, Complex.conj_natCast]
  have hexp : ((Real.exp (-Complex.normSq z) : ℝ) : ℂ) =
      ((Real.exp (-Complex.normSq z / 2) : ℝ) : ℂ) * ((Real.exp (-Complex.normSq z / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, ← Real.exp_add]
    congr 2
    ring
  have hring : ∀ w c1 c2 S1 S2 : ℂ,
      w * c1 * S1 * (w * c2 * S2) = c1 * c2 * (w * w * (S1 * S2)) := by
    intros; ring
  rw [hstar, hexp]
  push_cast
  rw [hring, Finset.sum_mul_sum, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j' _ => ?_
  rw [cf, cf, neg_pow (star z), neg_pow z, pow_add, pow_add, Complex.star_def]
  ring

/-- The one-mode integrand at `p = (ξ_q, ξ_p)`. -/
private def modeFn (m k m' k' : ℕ) (p : ℝ × ℝ) : ℂ :=
  displacementMatrix (zc p) m k * star (displacementMatrix (zc p) m' k')

private lemma modeFn_eq (m k m' k' : ℕ) (p : ℝ × ℝ) :
    modeFn m k m' k' p =
      ((Real.sqrt ((m.factorial : ℝ) * (k.factorial : ℝ)) *
          Real.sqrt ((m'.factorial : ℝ) * (k'.factorial : ℝ)) : ℝ) : ℂ) *
        ∑ j ∈ range (min m k + 1), ∑ j' ∈ range (min m' k' + 1),
          cf m k j * cf m' k' j' * G (m - j + (k' - j')) (k - j + (m' - j')) p :=
  disp_mul_star (zc p) m k m' k'

private lemma modeFn_integrable (m k m' k' : ℕ) : Integrable (modeFn m k m' k') := by
  refine (integrable_congr (Filter.Eventually.of_forall (modeFn_eq m k m' k'))).mpr ?_
  refine Integrable.const_mul ?_ _
  refine integrable_finsetSum _ fun j _ => integrable_finsetSum _ fun j' _ => ?_
  exact (G_integrable _ _).const_mul _

/-- **One mode**: `∫ D(z)_{mk} conj(D(z)_{m'k'}) dξ_q dξ_p = 2π δ_{mm'} δ_{kk'}`. -/
private lemma modeFn_integral (m k m' k' : ℕ) :
    ∫ p : ℝ × ℝ, modeFn m k m' k' p = if m = m' ∧ k = k' then 2 * (Real.pi : ℂ) else 0 := by
  simp_rw [modeFn_eq]
  rw [integral_const_mul, integral_finsetSum _ (fun j _ =>
    integrable_finsetSum _ fun j' _ => (G_integrable _ _).const_mul _)]
  simp_rw [integral_finsetSum _ (fun j' _ => (G_integrable _ _).const_mul _),
    integral_const_mul, G_integral]
  have hM : ∀ a b : ℕ, (if a = b then 2 * (Real.pi : ℂ) * (a.factorial : ℂ) else 0) =
      2 * Real.pi * Mm a b := by
    intro a b
    unfold Mm
    split_ifs <;> simp
  simp_rw [hM]
  have hS : ∑ j ∈ range (min m k + 1), ∑ j' ∈ range (min m' k' + 1),
      cf m k j * cf m' k' j' * (2 * Real.pi * Mm (m - j + (k' - j')) (k - j + (m' - j'))) =
      2 * Real.pi * Sc m k m' k' := by
    unfold Sc
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j' _ => ?_
    ring
  rw [hS, Sc_eq]
  by_cases h : m = m' ∧ k = k'
  · obtain ⟨rfl, rfl⟩ := h
    rw [if_pos ⟨rfl, rfl⟩, if_pos ⟨rfl, rfl⟩, Real.mul_self_sqrt (by positivity)]
    have f1 : ((m.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have f2 : ((k.factorial : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    push_cast
    field_simp
  · rw [if_neg h, if_neg h]
    simp

/-! ### Assembling the modes -/

/-- Currying `ℝ^{n × 2} → (ℝ²)ⁿ` preserves Lebesgue measure. -/
private lemma volume_preserving_curry (n : ℕ) :
    MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin 2) ℝ) volume volume := by
  have h : MeasurePreserving (MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).symm volume volume := by
    refine ⟨(MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).symm.measurable, ?_⟩
    refine (Measure.pi_eq fun s _ => ?_).symm
    rw [MeasurableEquiv.map_apply]
    have hpre : (MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).symm ⁻¹' (Set.univ.pi s) =
        Set.univ.pi fun i : Fin n => Set.univ.pi fun j : Fin 2 => s (i, j) := by
      ext f
      simp [Set.mem_pi, Prod.forall, MeasurableEquiv.curry]
    rw [hpre, volume_pi_pi, Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [volume_pi_pi]
  exact h.symm _

/-- Regrouping the interleaved coordinates mode by mode: `ξ ↦ (j ↦ (ξ_{q,j}, ξ_{p,j}))`. -/
private def modeEquiv (n : ℕ) : (Fin n × Fin 2 → ℝ) ≃ᵐ (Fin n → ℝ × ℝ) :=
  (MeasurableEquiv.curry (Fin n) (Fin 2) ℝ).trans
    (MeasurableEquiv.piCongrRight fun _ : Fin n => MeasurableEquiv.finTwoArrow)

private lemma modeEquiv_apply (n : ℕ) (ξ : Fin n × Fin 2 → ℝ) (j : Fin n) :
    modeEquiv n ξ j = (ξ (j, 0), ξ (j, 1)) := rfl

private lemma modeEquiv_measurePreserving (n : ℕ) :
    MeasurePreserving (modeEquiv n) volume volume :=
  (volume_preserving_curry n).trans
    (volume_preserving_pi (fun _ : Fin n => volume_preserving_finTwoArrow ℝ))

/-- **Orthogonality relations for the Fock matrix elements of the Weyl operators**:
`∫_{ℝ²ⁿ} W(ξ)_{uv} conj(W(ξ)_{u'v'}) dξ = (2π)ⁿ δ_{uu'} δ_{vv'}`, with an integrable integrand. -/
theorem solution {n : ℕ} (u v u' v' : Occupation (Fin n)) :
    Integrable (fun ξ : Fin n × Fin 2 → ℝ =>
      oscillatorWeylKernel ξ u v * star (oscillatorWeylKernel ξ u' v')) ∧
    ∫ ξ : Fin n × Fin 2 → ℝ, oscillatorWeylKernel ξ u v * star (oscillatorWeylKernel ξ u' v') =
      if u = u' ∧ v = v' then (((2 * Real.pi) ^ n : ℝ) : ℂ) else 0 := by
  have he := modeEquiv_measurePreserving n
  let F : (Fin n → ℝ × ℝ) → ℂ := fun q => ∏ j, modeFn (u j) (v j) (u' j) (v' j) (q j)
  have hfun : (fun ξ : Fin n × Fin 2 → ℝ =>
      oscillatorWeylKernel ξ u v * star (oscillatorWeylKernel ξ u' v')) =
      fun ξ => F (modeEquiv n ξ) := by
    funext ξ
    simp only [F, modeEquiv_apply]
    unfold oscillatorWeylKernel modeFn zc
    rw [star_prod, ← Finset.prod_mul_distrib]
  have hF : Integrable F :=
    Integrable.fintype_prod (μ := fun _ : Fin n => (volume : Measure (ℝ × ℝ)))
      (f := fun j => modeFn (u j) (v j) (u' j) (v' j))
      (fun j => modeFn_integrable _ _ _ _)
  have hFi : ∫ q, F q = ∏ j, ∫ p, modeFn (u j) (v j) (u' j) (v' j) p :=
    integral_fintype_prod_volume_eq_prod (fun j => modeFn (u j) (v j) (u' j) (v' j))
  rw [hfun]
  refine ⟨(he.integrable_comp_emb (modeEquiv n).measurableEmbedding).mpr hF, ?_⟩
  rw [he.integral_comp' F, hFi]
  simp_rw [modeFn_integral]
  by_cases h : u = u' ∧ v = v'
  · obtain ⟨rfl, rfl⟩ := h
    simp only [and_self, if_true]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    push_cast
    ring
  · rw [if_neg h]
    have hex : ∃ j, ¬ (u j = u' j ∧ v j = v' j) := by
      apply not_forall.mp
      intro hall
      exact h ⟨funext fun j => (hall j).1, funext fun j => (hall j).2⟩
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)
