-- Prove2me | solution 1 for BosonicResources.multivariateGaussian_density
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T10:37:02.877633+00:00
-- url     : https://prove2.me/submissions/ff55c3a9-8033-440f-81cb-fa9ab81061be

import Mathlib
import Theorems.hex_82.hex_4d.Thm_BosonicResources_gaussian_quadratic_fourier

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources

/-!
# Density of a non-degenerate multivariate Gaussian measure

Solution of `BosonicResources.multivariateGaussian_density`: for a positive definite covariance matrix `S`,

`N(μ, S) = ((2π)^d det S)^{-1/2} exp(−½ (x − μ)ᵀ S⁻¹ (x − μ)) dx` on `EuclideanSpace ℝ ι`.

Both sides are finite measures on a finite-dimensional inner product space, so it suffices to compare their
characteristic functions (`MeasureTheory.Measure.ext_of_charFun`).

* `integrable_gauss_pi`, `integrable_gauss_shift_pi`: `x ↦ exp(−½ (x−m)ᵀA(x−m))` is integrable on `ι → ℝ`
  (the integrability clause of `gaussian_quadratic_fourier` at `b = 0`, then a translation).
* `fourier_gauss_shift_pi`: `∫ e^{i t·x} exp(−½ (x−m)ᵀA(x−m)) dx = e^{i t·m} √((2π)^d/det A) exp(−½ tᵀA⁻¹t)`
  (translation invariance of Lebesgue measure and `gaussian_quadratic_fourier`).
* `measurableEmbedding_ofLp`, `integrable_gauss_euclid`, `fourier_gauss_euclid`: the same two statements on
  `EuclideanSpace ℝ ι`, transported along the volume preserving identification `WithLp.ofLp` with `ι → ℝ`.
* `gauss_norm_const`: `((2π)^d det S)^{-1/2} · √((2π)^d / det S⁻¹) = 1`.
* `solution`: the density measure is finite (integrable density), its characteristic function is
  `∫ e^{i⟨x,t⟩} g(x) dx = e^{i⟨t,μ⟩ − ½ tᵀSt}` by the lemmas above with `A = S⁻¹`, and this is the characteristic
  function of `multivariateGaussian μ S` (`charFun_multivariateGaussian`).
-/

noncomputable section

/-- The centred Gaussian weight is integrable on `ι → ℝ`. -/
private lemma integrable_gauss_pi {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.PosDef) :
    Integrable (fun x : ι → ℝ => Real.exp (-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)))) := by
  have h := (gaussian_quadratic_fourier A hA 0).1.norm
  refine h.congr (Filter.Eventually.of_forall fun x => ?_)
  simp [Complex.norm_exp]

/-- The shifted Gaussian weight is integrable on `ι → ℝ`. -/
private lemma integrable_gauss_shift_pi {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.PosDef) (m : ι → ℝ) :
    Integrable (fun x : ι → ℝ => Real.exp (-(1 / 2) * ((x - m) ⬝ᵥ (A *ᵥ (x - m))))) :=
  (integrable_gauss_pi A hA).comp_sub_right m

/-- Fourier transform of the shifted Gaussian weight on `ι → ℝ`. -/
private lemma fourier_gauss_shift_pi {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.PosDef) (m t : ι → ℝ) :
    ∫ x : ι → ℝ, Complex.exp (((t ⬝ᵥ x : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(1 / 2) * ((x - m) ⬝ᵥ (A *ᵥ (x - m)))) : ℝ) : ℂ) =
      Complex.exp (((t ⬝ᵥ m : ℝ) : ℂ) * Complex.I) *
        ((Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det) *
          Real.exp (-(1 / 2) * (t ⬝ᵥ (A⁻¹ *ᵥ t))) : ℝ) : ℂ) := by
  -- substitute `x ↦ x + m`
  rw [← integral_add_right_eq_self _ m]
  have hpt : ∀ x : ι → ℝ, Complex.exp (((t ⬝ᵥ (x + m) : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(1 / 2) * ((x + m - m) ⬝ᵥ (A *ᵥ (x + m - m)))) : ℝ) : ℂ) =
      Complex.exp (((t ⬝ᵥ m : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((-(1 / 2) * (x ⬝ᵥ (A *ᵥ x)) : ℝ) : ℂ) + Complex.I * ((t ⬝ᵥ x : ℝ) : ℂ)) := by
    intro x
    rw [add_sub_cancel_right, Complex.ofReal_exp, ← Complex.exp_add, ← Complex.exp_add,
      dotProduct_add]
    congr 1
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, (gaussian_quadratic_fourier A hA t).2]

/-- The identity map `EuclideanSpace ℝ ι → (ι → ℝ)` is a measurable embedding. -/
private lemma measurableEmbedding_ofLp {ι : Type} [Fintype ι] :
    MeasurableEmbedding (WithLp.ofLp : EuclideanSpace ℝ ι → ι → ℝ) :=
  (MeasurableEquiv.toLp 2 (ι → ℝ)).symm.measurableEmbedding

/-- The Gaussian density (with an arbitrary normalisation `c`) is integrable on `EuclideanSpace ℝ ι`. -/
private lemma integrable_gauss_euclid {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.PosDef) (m : ι → ℝ) (c : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ ι =>
      c * Real.exp (-(1 / 2) * ((WithLp.ofLp x - m) ⬝ᵥ (A *ᵥ (WithLp.ofLp x - m))))) := by
  have h := ((PiLp.volume_preserving_ofLp ι).integrable_comp_emb measurableEmbedding_ofLp).mpr
    ((integrable_gauss_shift_pi A hA m).const_mul c)
  exact h

/-- Fourier transform of the Gaussian density on `EuclideanSpace ℝ ι`. -/
private lemma fourier_gauss_euclid {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.PosDef) (m t : ι → ℝ) (c : ℝ) :
    ∫ x : EuclideanSpace ℝ ι, Complex.exp (((t ⬝ᵥ WithLp.ofLp x : ℝ) : ℂ) * Complex.I) *
        ((c * Real.exp (-(1 / 2) * ((WithLp.ofLp x - m) ⬝ᵥ (A *ᵥ (WithLp.ofLp x - m)))) : ℝ) : ℂ) =
      Complex.exp (((t ⬝ᵥ m : ℝ) : ℂ) * Complex.I) *
        ((c * Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / A.det) *
          Real.exp (-(1 / 2) * (t ⬝ᵥ (A⁻¹ *ᵥ t))) : ℝ) : ℂ) := by
  -- transport the integral to `ι → ℝ`
  have h := (PiLp.volume_preserving_ofLp ι).integral_comp measurableEmbedding_ofLp
    (fun y : ι → ℝ => Complex.exp (((t ⬝ᵥ y : ℝ) : ℂ) * Complex.I) *
        ((c * Real.exp (-(1 / 2) * ((y - m) ⬝ᵥ (A *ᵥ (y - m)))) : ℝ) : ℂ))
  rw [h]
  have hpt : ∀ y : ι → ℝ, Complex.exp (((t ⬝ᵥ y : ℝ) : ℂ) * Complex.I) *
        ((c * Real.exp (-(1 / 2) * ((y - m) ⬝ᵥ (A *ᵥ (y - m)))) : ℝ) : ℂ) =
      (c : ℂ) * (Complex.exp (((t ⬝ᵥ y : ℝ) : ℂ) * Complex.I) *
        ((Real.exp (-(1 / 2) * ((y - m) ⬝ᵥ (A *ᵥ (y - m)))) : ℝ) : ℂ)) := by
    intro y
    push_cast
    ring
  simp_rw [hpt]
  rw [integral_const_mul, fourier_gauss_shift_pi A hA m t]
  push_cast
  ring

/-- The normalisation constant of the Gaussian density cancels the constant of the Fourier integral. -/
private lemma gauss_norm_const {ι : Type} [Fintype ι] [DecidableEq ι] (S : Matrix ι ι ℝ)
    (hS : S.PosDef) :
    1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * S.det) *
      Real.sqrt ((2 * Real.pi) ^ Fintype.card ι / S⁻¹.det) = 1 := by
  have hdet : 0 < S.det := hS.det_pos
  have hX : 0 < (2 * Real.pi) ^ Fintype.card ι * S.det := by positivity
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv', div_inv_eq_mul]
  exact one_div_mul_cancel (Real.sqrt_pos.mpr hX).ne'

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (μ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) (hS : S.PosDef) :
    multivariateGaussian μ S =
      (volume : Measure (EuclideanSpace ℝ ι)).withDensity (fun x =>
        ENNReal.ofReal (1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * S.det) *
          Real.exp (-(1 / 2) * ((WithLp.ofLp x - WithLp.ofLp μ) ⬝ᵥ
            (S⁻¹ *ᵥ (WithLp.ofLp x - WithLp.ofLp μ)))))) := by
  have hSi : S⁻¹.PosDef := hS.inv
  -- the density is integrable, so the right-hand side is a finite measure
  have hint := integrable_gauss_euclid S⁻¹ hSi (WithLp.ofLp μ)
    (1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * S.det))
  have hfin : IsFiniteMeasure ((volume : Measure (EuclideanSpace ℝ ι)).withDensity (fun x =>
        ENNReal.ofReal (1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * S.det) *
          Real.exp (-(1 / 2) * ((WithLp.ofLp x - WithLp.ofLp μ) ⬝ᵥ
            (S⁻¹ *ᵥ (WithLp.ofLp x - WithLp.ofLp μ))))))) :=
    isFiniteMeasure_withDensity_ofReal hint.hasFiniteIntegral
  -- two finite measures with the same characteristic function are equal
  refine Measure.ext_of_charFun (funext fun t => ?_)
  rw [charFun_multivariateGaussian hS.posSemidef, charFun_apply,
    integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Filter.Eventually.of_forall fun x => ENNReal.ofReal_lt_top)]
  have hpt : ∀ x : EuclideanSpace ℝ ι,
      (ENNReal.ofReal (1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * S.det) *
          Real.exp (-(1 / 2) * ((WithLp.ofLp x - WithLp.ofLp μ) ⬝ᵥ
            (S⁻¹ *ᵥ (WithLp.ofLp x - WithLp.ofLp μ)))))).toReal •
        Complex.exp (((inner ℝ x t : ℝ) : ℂ) * Complex.I) =
      Complex.exp (((WithLp.ofLp t ⬝ᵥ WithLp.ofLp x : ℝ) : ℂ) * Complex.I) *
        ((1 / Real.sqrt ((2 * Real.pi) ^ Fintype.card ι * S.det) *
          Real.exp (-(1 / 2) * ((WithLp.ofLp x - WithLp.ofLp μ) ⬝ᵥ
            (S⁻¹ *ᵥ (WithLp.ofLp x - WithLp.ofLp μ)))) : ℝ) : ℂ) := by
    intro x
    rw [ENNReal.toReal_ofReal (by positivity), EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial, Complex.real_smul, mul_comm]
  simp_rw [hpt]
  -- the Fourier transform of the density, with `A = S⁻¹`
  rw [fourier_gauss_euclid S⁻¹ hSi (WithLp.ofLp μ) (WithLp.ofLp t), gauss_norm_const S hS,
    Matrix.nonsing_inv_nonsing_inv S hS.det_pos.ne'.isUnit, EuclideanSpace.inner_eq_star_dotProduct,
    star_trivial, one_mul, Complex.ofReal_exp, ← Complex.exp_add, dotProduct_comm]
  congr 1
  push_cast
  ring
