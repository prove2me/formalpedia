-- Prove2me | solution 1 for GaussianBCSecondOrder.info_density_berry_esseen
-- status  : ACCEPTED   (prove)
-- author  : @Glitzy
-- created : 2026-11-27T17:12:47.991485+00:00
-- url     : https://prove2.me/submissions/5132f0dd-87a4-4386-9975-34367193dbc5

import Mathlib
import Definitions.hex_d8.hex_2d.Def_GaussianBCSecondOrder_Superposition
import Theorems.hex_45.hex_61.Thm_BerryEsseenFeller_berry_esseen

open MeasureTheory ProbabilityTheory Filter Topology Set

namespace GaussianBCSecondOrder

namespace GC

/-! ### An explicit representation of centered bivariate Gaussian laws -/

/-- The plane `ℝ²` as a Euclidean space. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The covariance matrix of `(q G₀, c G₀ + s G₁)` for independent standard Gaussians. -/
noncomputable def M (q c s : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![q ^ 2, c * q; c * q, c ^ 2 + s ^ 2]

theorem M_posSemidef (q c s : ℝ) : (M q c s).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ fun x => ?_
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [M, Matrix.conjTranspose]
  · simp [M, dotProduct, Matrix.mulVec, Fin.sum_univ_two]
    nlinarith [sq_nonneg (q * x 0 + c * x 1), sq_nonneg (s * x 1)]

/-- The law of two independent standard Gaussians. -/
noncomputable def G2 : Measure (Fin 2 → ℝ) := Measure.pi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure G2 := by
  unfold G2
  infer_instance

/-- The linear map `(g₀, g₁) ↦ (q g₀, c g₀ + s g₁)`. -/
noncomputable def lin (q c s : ℝ) (g : Fin 2 → ℝ) : E2 :=
  WithLp.toLp 2 ![q * g 0, c * g 0 + s * g 1]

theorem measurable_lin (q c s : ℝ) : Measurable (lin q c s) := by
  unfold lin
  refine (WithLp.measurable_toLp 2 _).comp (measurable_pi_iff.2 fun i => ?_)
  fin_cases i <;> simp <;> fun_prop

theorem rep (q c s : ℝ) : multivariateGaussian (0 : E2) (M q c s) = G2.map (lin q c s) := by
  have hm : Measurable (lin q c s) := measurable_lin q c s
  have : IsProbabilityMeasure (G2.map (lin q c s)) :=
    Measure.isProbabilityMeasure_map hm.aemeasurable
  apply Measure.ext_of_charFun (E := E2)
  ext t
  rw [charFun_multivariateGaussian (M_posSemidef q c s), charFun_apply,
    integral_map hm.aemeasurable (by fun_prop)]
  have key : ∫ g, Complex.exp (↑(inner ℝ (lin q c s g) t) * Complex.I) ∂G2 =
      charFun (G2.map (WithLp.toLp 2)) (WithLp.toLp 2 ![q * t 0 + c * t 1, s * t 1]) := by
    rw [charFun_apply, integral_map (by fun_prop) (by fun_prop)]
    congr 1
    ext g
    congr 2
    simp [lin, PiLp.inner_apply, Fin.sum_univ_two]
    ring
  rw [key]
  unfold G2
  rw [charFun_pi]
  simp [Fin.prod_univ_two, charFun_gaussianReal, M, dotProduct, Matrix.mulVec]
  rw [← Complex.exp_add]
  congr 1
  ring

end GC

namespace Mom

open GC

/-! ### Moments of the standard Gaussian -/

/-- The `k`-th moment of the standard Gaussian. -/
noncomputable def mom (k : ℕ) : ℝ := ∫ x, x ^ k ∂(gaussianReal 0 1)

theorem integrable_pow (k : ℕ) : Integrable (fun x : ℝ => x ^ k) (gaussianReal 0 1) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp
  · have h := (memLp_id_gaussianReal' (μ := 0) (v := 1) (k : ENNReal) (by simp)).integrable_norm_pow
      hk.ne'
    refine h.mono' (by fun_prop) (ae_of_all _ fun x => ?_)
    simp [norm_pow]

theorem hasDerivAt_F (t : ℝ) :
    HasDerivAt (fun t : ℝ => Real.exp (t ^ 2 / 2)) (t * Real.exp (t ^ 2 / 2)) t := by
  have hin : HasDerivAt (fun t : ℝ => t ^ 2 / 2) t t :=
    ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by norm_num)
  exact hin.exp.congr_deriv (by ring)

theorem hasDerivAt_cubic (c0 c1 c2 c3 t : ℝ) :
    HasDerivAt (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3)
      (c1 + 2 * c2 * t + 3 * c3 * t ^ 2) t := by
  have := (((hasDerivAt_const t c0).fun_add ((hasDerivAt_id' t).const_mul c1)).fun_add
    ((hasDerivAt_pow 2 t).const_mul c2)).fun_add ((hasDerivAt_pow 3 t).const_mul c3)
  exact this.congr_deriv (by norm_num; ring)

theorem deriv_cubic_mul_F (c0 c1 c2 c3 : ℝ) :
    deriv (fun t : ℝ => (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3) * Real.exp (t ^ 2 / 2)) =
      fun t => ((c1 + 2 * c2 * t + 3 * c3 * t ^ 2) +
        t * (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3)) * Real.exp (t ^ 2 / 2) := by
  funext t
  rw [((hasDerivAt_cubic c0 c1 c2 c3 t).fun_mul (hasDerivAt_F t)).deriv]
  ring

theorem mom_eq_iteratedDeriv (k : ℕ) :
    mom k = iteratedDeriv k (fun t : ℝ => Real.exp (t ^ 2 / 2)) 0 := by
  have h := iteratedDeriv_mgf_zero (X := fun x : ℝ => x) (μ := gaussianReal 0 1) (by simp) k
  rw [mgf_fun_id_gaussianReal] at h
  have e : (fun t : ℝ => Real.exp (0 * t + ((1 : NNReal) : ℝ) * t ^ 2 / 2)) =
      fun t => Real.exp (t ^ 2 / 2) := by
    funext t
    simp
  rw [e] at h
  rw [h]
  rfl

theorem F_eq : (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
    fun t => (1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2) := by
  funext t
  ring

theorem d1 : deriv (fun t : ℝ => (1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2)) =
    fun t => (0 + 1 * t + 0 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_cubic_mul_F]
  funext t
  ring

theorem d2 : deriv (fun t : ℝ => (0 + 1 * t + 0 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2)) =
    fun t => (1 + 0 * t + 1 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_cubic_mul_F]
  funext t
  ring

theorem d3 : deriv (fun t : ℝ => (1 + 0 * t + 1 * t ^ 2 + 0 * t ^ 3) * Real.exp (t ^ 2 / 2)) =
    fun t => (0 + 3 * t + 0 * t ^ 2 + 1 * t ^ 3) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_cubic_mul_F]
  funext t
  ring

theorem d4 : deriv (fun t : ℝ => (0 + 3 * t + 0 * t ^ 2 + 1 * t ^ 3) * Real.exp (t ^ 2 / 2)) =
    fun t => (3 + 6 * t ^ 2 + t ^ 4) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_cubic_mul_F]
  funext t
  ring

theorem mom_zero : mom 0 = 1 := by simp [mom]

theorem mom_one : mom 1 = 0 := by simp [mom]

theorem mom_two : mom 2 = 1 := by
  rw [mom_eq_iteratedDeriv, F_eq, show (2 : ℕ) = 0 + 1 + 1 from rfl]
  simp only [iteratedDeriv_succ', iteratedDeriv_zero, d1, d2]
  simp

theorem mom_three : mom 3 = 0 := by
  rw [mom_eq_iteratedDeriv, F_eq, show (3 : ℕ) = 0 + 1 + 1 + 1 from rfl]
  simp only [iteratedDeriv_succ', iteratedDeriv_zero, d1, d2, d3]
  simp

theorem mom_four : mom 4 = 3 := by
  rw [mom_eq_iteratedDeriv, F_eq, show (4 : ℕ) = 0 + 1 + 1 + 1 + 1 from rfl]
  simp only [iteratedDeriv_succ', iteratedDeriv_zero, d1, d2, d3, d4]
  simp

/-! ### Polynomial integrals against two independent standard Gaussians -/

theorem integrable_mono (i j : ℕ) : Integrable (fun g : Fin 2 → ℝ => g 0 ^ i * g 1 ^ j) G2 := by
  have h := Integrable.fintype_prod (μ := fun _ : Fin 2 => gaussianReal 0 1)
    (f := fun (k : Fin 2) (x : ℝ) => x ^ (![i, j] k)) (fun k => integrable_pow _)
  simpa [G2, Fin.prod_univ_two] using h

theorem integral_mono (i j : ℕ) : ∫ g, g 0 ^ i * g 1 ^ j ∂G2 = mom i * mom j := by
  have h := integral_fintype_prod_eq_prod (μ := fun _ : Fin 2 => gaussianReal 0 1)
    (fun (k : Fin 2) (x : ℝ) => x ^ (![i, j] k))
  simpa [G2, Fin.prod_univ_two, mom] using h

/-- A polynomial of degree at most four in each of two variables, given by its coefficients. -/
noncomputable def poly (co : Fin 5 → Fin 5 → ℝ) (g : Fin 2 → ℝ) : ℝ :=
  ∑ i : Fin 5, ∑ j : Fin 5, co i j * (g 0 ^ (i : ℕ) * g 1 ^ (j : ℕ))

theorem integrable_poly (co : Fin 5 → Fin 5 → ℝ) : Integrable (poly co) G2 := by
  change Integrable (fun g : Fin 2 → ℝ =>
    ∑ i : Fin 5, ∑ j : Fin 5, co i j * (g 0 ^ (i : ℕ) * g 1 ^ (j : ℕ))) G2
  have h1 : ∀ i j : Fin 5, Integrable
      (fun g : Fin 2 → ℝ => co i j * (g 0 ^ (i : ℕ) * g 1 ^ (j : ℕ))) G2 :=
    fun i j => (integrable_mono _ _).const_mul _
  exact integrable_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => h1 i j

theorem integral_poly (co : Fin 5 → Fin 5 → ℝ) :
    ∫ g, poly co g ∂G2 = ∑ i : Fin 5, ∑ j : Fin 5, co i j * (mom i * mom j) := by
  have h1 : ∀ i j : Fin 5, Integrable
      (fun g : Fin 2 → ℝ => co i j * (g 0 ^ (i : ℕ) * g 1 ^ (j : ℕ))) G2 :=
    fun i j => (integrable_mono _ _).const_mul _
  unfold poly
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => h1 i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h1 i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_const_mul, integral_mono]

/-! ### Moments of a linear-plus-quadratic function of a Gaussian pair -/

/-- `a X + b X² + a' Y + b' Y²` with `X = q g₀`, `Y = c g₀ + s g₁`. -/
def hG (q c s a b a' b' : ℝ) (g : Fin 2 → ℝ) : ℝ :=
  a * (q * g 0) + b * (q * g 0) ^ 2 + a' * (c * g 0 + s * g 1) + b' * (c * g 0 + s * g 1) ^ 2

theorem hG_eq_poly (q c s a b a' b' : ℝ) :
    hG q c s a b a' b' = poly
      ![![0, a' * s, b' * s ^ 2, 0, 0],
      ![a * q + a' * c, 2 * b' * c * s, 0, 0, 0],
      ![b * q ^ 2 + b' * c ^ 2, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0],
      ![0, 0, 0, 0, 0]] := by
  funext g
  simp [hG, poly, Fin.sum_univ_five]
  ring

theorem hG_sq_eq_poly (q c s a b a' b' : ℝ) :
    (fun g => hG q c s a b a' b' g ^ 2) = poly
      ![![0, 0, a' ^ 2 * s ^ 2, 2 * a' * b' * s ^ 3, b' ^ 2 * s ^ 4],
      ![0, 2 * c * s * a' ^ 2 + 2 * a * a' * q * s, 2 * a * b' * q * s ^ 2 + 6 * a' * b' * c * s ^ 2, 4 * c * b' ^ 2 * s ^ 3, 0],
      ![a ^ 2 * q ^ 2 + a' ^ 2 * c ^ 2 + 2 * a * a' * c * q, 2 * a' * b * s * q ^ 2 + 6 * a' * b' * s * c ^ 2 + 4 * a * b' * c * q * s, 6 * b' ^ 2 * c ^ 2 * s ^ 2 + 2 * b * b' * q ^ 2 * s ^ 2, 0, 0],
      ![2 * a * b * q ^ 3 + 2 * a' * b' * c ^ 3 + 2 * a * b' * q * c ^ 2 + 2 * a' * b * c * q ^ 2, 4 * s * b' ^ 2 * c ^ 3 + 4 * b * b' * c * s * q ^ 2, 0, 0, 0],
      ![b ^ 2 * q ^ 4 + b' ^ 2 * c ^ 4 + 2 * b * b' * c ^ 2 * q ^ 2, 0, 0, 0, 0]] := by
  funext g
  simp [hG, poly, Fin.sum_univ_five]
  ring

theorem integral_hG (q c s a b a' b' : ℝ) :
    ∫ g, hG q c s a b a' b' g ∂G2 = b * q ^ 2 + b' * (c ^ 2 + s ^ 2) := by
  rw [hG_eq_poly, integral_poly]
  simp [Fin.sum_univ_five, mom_zero, mom_one, mom_two, mom_three, mom_four]
  ring

theorem integral_hG_sq (q c s a b a' b' : ℝ) :
    ∫ g, hG q c s a b a' b' g ^ 2 ∂G2 =
      (b * q ^ 2 + b' * (c ^ 2 + s ^ 2)) ^ 2 +
        (a ^ 2 * q ^ 2 + 2 * b ^ 2 * q ^ 4 + a' ^ 2 * (c ^ 2 + s ^ 2) +
          2 * b' ^ 2 * (c ^ 2 + s ^ 2) ^ 2 + 2 * a * a' * (c * q) + 4 * b * b' * (c * q) ^ 2) := by
  rw [hG_sq_eq_poly, integral_poly]
  simp [Fin.sum_univ_five, mom_zero, mom_one, mom_two, mom_three, mom_four]
  ring

/-- `a w₀ + b w₀² + a' w₁ + b' w₁²` as a function of a pair. -/
def H (a b a' b' : ℝ) (w : E2) : ℝ := a * w 0 + b * w 0 ^ 2 + a' * w 1 + b' * w 1 ^ 2

theorem H_lin (q c s a b a' b' : ℝ) (g : Fin 2 → ℝ) :
    H a b a' b' (lin q c s g) = hG q c s a b a' b' g := by
  simp [H, hG, lin]

theorem measurable_H (a b a' b' : ℝ) : Measurable (H a b a' b') := by
  unfold H
  fun_prop

/-- Mean and variance of `a X + b X² + a' Y + b' Y²` for `(X, Y) ∼ N(0, M q c s)`. -/
theorem pair_moments (q c s a b a' b' : ℝ) :
    MemLp (H a b a' b') 2 (multivariateGaussian (0 : E2) (M q c s)) ∧
    ∫ w, H a b a' b' w ∂(multivariateGaussian (0 : E2) (M q c s)) =
      b * q ^ 2 + b' * (c ^ 2 + s ^ 2) ∧
    variance (H a b a' b') (multivariateGaussian (0 : E2) (M q c s)) =
      a ^ 2 * q ^ 2 + 2 * b ^ 2 * q ^ 4 + a' ^ 2 * (c ^ 2 + s ^ 2) +
        2 * b' ^ 2 * (c ^ 2 + s ^ 2) ^ 2 + 2 * a * a' * (c * q) + 4 * b * b' * (c * q) ^ 2 := by
  have hm := measurable_H a b a' b'
  have hl := measurable_lin q c s
  have hint2 : Integrable (fun w => H a b a' b' w ^ 2)
      (multivariateGaussian (0 : E2) (M q c s)) := by
    rw [rep]
    refine (integrable_map_measure (hm.pow_const 2).aestronglyMeasurable hl.aemeasurable).2 ?_
    have : (fun w => H a b a' b' w ^ 2) ∘ lin q c s = fun g => hG q c s a b a' b' g ^ 2 := by
      funext g
      simp [H_lin]
    rw [this, hG_sq_eq_poly]
    exact integrable_poly _
  have hL2 : MemLp (H a b a' b') 2 (multivariateGaussian (0 : E2) (M q c s)) :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).2 hint2
  have hE : ∫ w, H a b a' b' w ∂(multivariateGaussian (0 : E2) (M q c s)) =
      b * q ^ 2 + b' * (c ^ 2 + s ^ 2) := by
    rw [rep, integral_map hl.aemeasurable hm.aestronglyMeasurable]
    simp_rw [H_lin]
    exact integral_hG q c s a b a' b'
  have hE2 : ∫ w, H a b a' b' w ^ 2 ∂(multivariateGaussian (0 : E2) (M q c s)) =
      (b * q ^ 2 + b' * (c ^ 2 + s ^ 2)) ^ 2 +
        (a ^ 2 * q ^ 2 + 2 * b ^ 2 * q ^ 4 + a' ^ 2 * (c ^ 2 + s ^ 2) +
          2 * b' ^ 2 * (c ^ 2 + s ^ 2) ^ 2 + 2 * a * a' * (c * q) +
          4 * b * b' * (c * q) ^ 2) := by
    rw [rep, integral_map hl.aemeasurable (hm.pow_const 2).aestronglyMeasurable]
    simp_rw [H_lin]
    exact integral_hG_sq q c s a b a' b'
  refine ⟨hL2, hE, ?_⟩
  rw [variance_eq_sub hL2]
  change ∫ w, H a b a' b' w ^ 2 ∂(multivariateGaussian (0 : E2) (M q c s)) -
    (∫ w, H a b a' b' w ∂(multivariateGaussian (0 : E2) (M q c s))) ^ 2 = _
  rw [hE, hE2]
  ring

/-! ### The law of one noise pair -/

theorem noise_params (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    (1 / √S₁) ^ 2 = 1 / S₁ ∧ ρ / √S₂ * (1 / √S₁) = ρ / √(S₁ * S₂) ∧
      (ρ / √S₂) ^ 2 + (√(1 - ρ ^ 2) / √S₂) ^ 2 = 1 / S₂ := by
  have h1 : 0 < √S₁ := Real.sqrt_pos.2 hS₁
  have h2 : 0 < √S₂ := Real.sqrt_pos.2 hS₂
  have h3 : 0 ≤ 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  refine ⟨?_, ?_, ?_⟩
  · rw [div_pow, Real.sq_sqrt hS₁.le]
    simp
  · rw [Real.sqrt_mul hS₁.le]
    field_simp
  · rw [div_pow, div_pow, Real.sq_sqrt hS₂.le, Real.sq_sqrt h3]
    field_simp
    ring

theorem noiseCov_eq (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1) :
    noiseCov S₁ S₂ ρ = M (1 / √S₁) (ρ / √S₂) (√(1 - ρ ^ 2) / √S₂) := by
  obtain ⟨h1, h2, h3⟩ := noise_params S₁ S₂ ρ hS₁ hS₂ hρ
  unfold noiseCov M
  rw [h1, h2, h3]

/-- Mean and variance of `a Z₁ + b Z₁² + a' Z₂ + b' Z₂²` for one noise pair `(Z₁, Z₂)`. -/
theorem pairN (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (a b a' b' : ℝ) :
    MemLp (H a b a' b') 2 (multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ)) ∧
    ∫ w, H a b a' b' w ∂(multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ)) =
      b * (1 / S₁) + b' * (1 / S₂) ∧
    variance (H a b a' b') (multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ)) =
      1 / S₁ * a ^ 2 + 2 * b ^ 2 * (1 / S₁) ^ 2 + 1 / S₂ * a' ^ 2 + 2 * b' ^ 2 * (1 / S₂) ^ 2 +
        2 * (ρ / √(S₁ * S₂)) * (a * a') + 4 * b * b' * (ρ / √(S₁ * S₂)) ^ 2 := by
  obtain ⟨e1, e2, e3⟩ := noise_params S₁ S₂ ρ hS₁ hS₂ hρ
  have e4 : (1 / √S₁) ^ 4 = (1 / S₁) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, e1]
  rw [noiseCov_eq S₁ S₂ ρ hS₁ hS₂ hρ]
  obtain ⟨h1, h2, h3⟩ := pair_moments (1 / √S₁) (ρ / √S₂) (√(1 - ρ ^ 2) / √S₂) a b a' b'
  refine ⟨h1, ?_, ?_⟩
  · rw [h2, e1, e3]
  · rw [h3, e1, e4, e3, e2]
    ring

instance (S₁ S₂ ρ : ℝ) (n : ℕ) : IsProbabilityMeasure (noiseLaw S₁ S₂ ρ n) := by
  unfold noiseLaw
  infer_instance

/-! ### Sums over independent noise pairs -/

/-- Mean and variance of `∑ᵢ (aᵢ Z₁ᵢ + b Z₁ᵢ² + a'ᵢ Z₂ᵢ + b' Z₂ᵢ²)` under the noise law. -/
theorem sum_moments (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (a a' : Fin n → ℝ) (b b' : ℝ) :
    MemLp (fun z : Fin n → E2 => ∑ i, H (a i) b (a' i) b' (z i)) 2 (noiseLaw S₁ S₂ ρ n) ∧
    ∫ z, ∑ i, H (a i) b (a' i) b' (z i) ∂(noiseLaw S₁ S₂ ρ n) =
      n * (b * (1 / S₁) + b' * (1 / S₂)) ∧
    variance (fun z : Fin n → E2 => ∑ i, H (a i) b (a' i) b' (z i)) (noiseLaw S₁ S₂ ρ n) =
      1 / S₁ * ∑ i, a i ^ 2 + n * (2 * b ^ 2 * (1 / S₁) ^ 2) + 1 / S₂ * ∑ i, a' i ^ 2 +
        n * (2 * b' ^ 2 * (1 / S₂) ^ 2) + 2 * (ρ / √(S₁ * S₂)) * ∑ i, a i * a' i +
        n * (4 * b * b' * (ρ / √(S₁ * S₂)) ^ 2) := by
  have hp := fun i => pairN S₁ S₂ ρ hS₁ hS₂ hρ (a i) b (a' i) b'
  have hmem : ∀ i, MemLp (fun z : Fin n → E2 => H (a i) b (a' i) b' (z i)) 2
      (noiseLaw S₁ S₂ ρ n) := fun i =>
    (hp i).1.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n =>
        multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ)) i)
  refine ⟨memLp_finsetSum _ fun i _ => hmem i, ?_, ?_⟩
  · rw [integral_finsetSum _ (fun i _ => (hmem i).integrable one_le_two)]
    have hi : ∀ i, ∫ z, H (a i) b (a' i) b' (z i) ∂(noiseLaw S₁ S₂ ρ n) =
        b * (1 / S₁) + b' * (1 / S₂) := fun i => by
      unfold noiseLaw
      rw [integral_comp_eval
        (μ := fun _ : Fin n => multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ)) (i := i)
        (f := H (a i) b (a' i) b') (measurable_H _ _ _ _).aestronglyMeasurable]
      exact (hp i).2.1
    simp [hi]
    ring
  · have hv := variance_sum_pi
      (μ := fun _ : Fin n => multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ))
      (X := fun i w => H (a i) b (a' i) b' w) (fun i => (hp i).1)
    have hfun : (∑ i, fun ω : Fin n → E2 => H (a i) b (a' i) b' (ω i)) =
        fun z => ∑ i, H (a i) b (a' i) b' (z i) := by
      funext z
      simp [Finset.sum_apply]
    rw [hfun] at hv
    unfold noiseLaw
    rw [hv]
    simp_rw [fun i => (hp i).2.2]
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    ring

/-! ### Norms and inner products as coordinate sums -/

section coords

variable {n : ℕ}

theorem norm_expand (w : EuclideanSpace ℝ (Fin n)) (j : Fin 2) (z : Fin n → E2) :
    ‖w + noiseVec j z‖ ^ 2 = ‖w‖ ^ 2 + ∑ i, (2 * w i * z i j + z i j ^ 2) := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [noiseVec]
  ring

theorem norm_noise (j : Fin 2) (z : Fin n → E2) : ‖noiseVec j z‖ ^ 2 = ∑ i, z i j ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

theorem inner_eq_sum (u v : EuclideanSpace ℝ (Fin n)) : inner ℝ u v = ∑ i, u i * v i := by
  simp [PiLp.inner_apply, mul_comm]

theorem sum_sq_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, (c * v i) ^ 2 = c ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_sq_comb (p r : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, (p * u i + r * v i) ^ 2 =
      p ^ 2 * ‖u‖ ^ 2 + 2 * p * r * inner ℝ u v + r ^ 2 * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, inner_eq_sum,
    Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

theorem sum_mul_comb (c p r : ℝ) (u v : EuclideanSpace ℝ (Fin n)) :
    ∑ i, c * v i * (p * u i + r * v i) = c * p * inner ℝ u v + c * r * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, inner_eq_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-! ### The information densities as constants plus coordinate sums -/

theorem info₁_eq (S₁ α : ℝ) (u v : EuclideanSpace ℝ (Fin n)) (z : Fin n → E2) :
    info₁ S₁ α u v z =
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * (1 / S₁)) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α)) +
        ∑ i, H (1 / GaussianBCSecondOrder.condVar S₁ α * v i)
          (1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁))) 0 0 (z i) := by
  unfold info₁ logGaussianDensity
  rw [show u + v + noiseVec 0 z - (u + v) = noiseVec 0 z by abel,
    show u + v + noiseVec 0 z - u = v + noiseVec 0 z by abel, norm_expand, norm_noise]
  have hsum : ∑ i, H (1 / GaussianBCSecondOrder.condVar S₁ α * v i)
      (1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁))) 0 0 (z i) =
      (∑ i, (2 * v i * z i 0 + z i 0 ^ 2)) / (2 * GaussianBCSecondOrder.condVar S₁ α) -
        (∑ i, z i 0 ^ 2) / (2 * (1 / S₁)) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [H]
    ring
  rw [hsum]
  ring

/-- Common form of `ι₀` (receiver 1) and `ι₂` (receiver 2). -/
theorem infoX_eq (sv T : ℝ) (j : Fin 2) (u v : EuclideanSpace ℝ (Fin n)) (z : Fin n → E2) :
    logGaussianDensity n (sv) (u + v + noiseVec j z - u) -
        logGaussianDensity n T (u + v + noiseVec j z) =
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * sv) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * T) -
          ‖v‖ ^ 2 / (2 * sv) + ‖u + v‖ ^ 2 / (2 * T)) +
        ∑ i, ((1 / T * u i +
              (1 / T - 1 / sv) * v i) * z i j +
            (1 / (2 * T) - 1 / (2 * sv)) * z i j ^ 2) := by
  unfold logGaussianDensity
  rw [show u + v + noiseVec j z - u = v + noiseVec j z by abel, norm_expand v, norm_expand (u + v)]
  have hsum : ∑ i, ((1 / T * u i +
              (1 / T - 1 / sv) * v i) * z i j +
            (1 / (2 * T) - 1 / (2 * sv)) * z i j ^ 2) =
      (∑ i, (2 * (u + v) i * z i j + z i j ^ 2)) / (2 * T) -
        (∑ i, (2 * v i * z i j + z i j ^ 2)) / (2 * sv) := by
    rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [PiLp.add_apply]
    ring
  rw [hsum]
  ring

end coords

/-! ### Scalar identities -/

theorem alg_mean1 (S α N : ℝ) (hS : 0 < S) (hα : 0 < α) :
    N * α / (2 * (α + 1 / S)) + N * ((1 / (2 * (α + 1 / S)) - 1 / (2 * (1 / S))) * (1 / S)) = 0 := by
  have h : α + 1 / S ≠ 0 := by positivity
  field_simp
  ring

theorem alg_meanX (S α N : ℝ) (hS : 0 < S) (hα : 0 < α) :
    -(N * α / (2 * (α + 1 / S))) + N / (2 * (1 + 1 / S)) +
      N * ((1 / (2 * (1 + 1 / S)) - 1 / (2 * (α + 1 / S))) * (1 / S)) = 0 := by
  have h : α + 1 / S ≠ 0 := by positivity
  have h' : 1 + 1 / S ≠ 0 := by positivity
  field_simp
  ring

theorem alg_var1 (S α N : ℝ) (hS : 0 < S) (hα : 0 < α) :
    1 / S * ((1 / (α + 1 / S)) ^ 2 * (N * α)) +
        N * (2 * (1 / (2 * (α + 1 / S)) - 1 / (2 * (1 / S))) ^ 2 * (1 / S) ^ 2) =
      N * dispersion (α * S) := by
  have h : α + 1 / S ≠ 0 := by positivity
  have h2 : α * S + 1 ≠ 0 := by positivity
  unfold dispersion
  field_simp
  ring

theorem alg_varX (S α N : ℝ) (hS : 0 < S) (hα : 0 < α) :
    1 / S * ((1 / (1 + 1 / S)) ^ 2 * (N * (1 - α)) +
          2 * (1 / (1 + 1 / S)) * (1 / (1 + 1 / S) - 1 / (α + 1 / S)) * 0 +
          (1 / (1 + 1 / S) - 1 / (α + 1 / S)) ^ 2 * (N * α)) +
        N * (2 * (1 / (2 * (1 + 1 / S)) - 1 / (2 * (α + 1 / S))) ^ 2 * (1 / S) ^ 2) =
      N * (dispersion S + dispersion (α * S) - 2 * crossDispersion (α * S) S) := by
  have h : α + 1 / S ≠ 0 := by positivity
  have h' : 1 + 1 / S ≠ 0 := by positivity
  have h2 : α * S + 1 ≠ 0 := by positivity
  have h3 : S + 1 ≠ 0 := by positivity
  unfold dispersion crossDispersion
  field_simp
  ring

theorem log_s (S α : ℝ) (hS : 0 < S) (hα : 0 < α) :
    Real.log (2 * Real.pi * (α + 1 / S)) =
      Real.log (2 * Real.pi) + Real.log (1 + α * S) - Real.log S := by
  have h : α + 1 / S = (1 + α * S) / S := by
    field_simp
    ring
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [h, Real.log_mul hp.ne' (by positivity), Real.log_div (by positivity) hS.ne']
  ring

theorem log_T (S : ℝ) (hS : 0 < S) :
    Real.log (2 * Real.pi * (1 + 1 / S)) =
      Real.log (2 * Real.pi) + Real.log (1 + S) - Real.log S := by
  have h : 1 + 1 / S = (1 + S) / S := by
    field_simp
    ring
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [h, Real.log_mul hp.ne' (by positivity), Real.log_div (by positivity) hS.ne']
  ring

theorem log_inv (S : ℝ) (hS : 0 < S) :
    Real.log (2 * Real.pi * (1 / S)) = Real.log (2 * Real.pi) - Real.log S := by
  have hp : (0 : ℝ) < 2 * Real.pi := by positivity
  rw [Real.log_mul hp.ne' (by positivity), one_div, Real.log_inv]
  ring

/-! ### Constants plus coordinate sums -/

theorem const_sum (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (K : ℝ) (a a' : Fin n → ℝ) (b b' : ℝ) :
    MemLp (fun z : Fin n → E2 => K + ∑ i, H (a i) b (a' i) b' (z i)) 2 (noiseLaw S₁ S₂ ρ n) ∧
    ∫ z, (K + ∑ i, H (a i) b (a' i) b' (z i)) ∂(noiseLaw S₁ S₂ ρ n) =
      K + n * (b * (1 / S₁) + b' * (1 / S₂)) ∧
    variance (fun z : Fin n → E2 => K + ∑ i, H (a i) b (a' i) b' (z i)) (noiseLaw S₁ S₂ ρ n) =
      1 / S₁ * ∑ i, a i ^ 2 + n * (2 * b ^ 2 * (1 / S₁) ^ 2) + 1 / S₂ * ∑ i, a' i ^ 2 +
        n * (2 * b' ^ 2 * (1 / S₂) ^ 2) + 2 * (ρ / √(S₁ * S₂)) * ∑ i, a i * a' i +
        n * (4 * b * b' * (ρ / √(S₁ * S₂)) ^ 2) := by
  obtain ⟨hm, hE, hV⟩ := sum_moments S₁ S₂ ρ hS₁ hS₂ hρ n a a' b b'
  refine ⟨(memLp_const K).add hm, ?_, ?_⟩
  · rw [integral_add (integrable_const _) (hm.integrable one_le_two), hE]
    simp
  · rw [variance_const_add hm.aestronglyMeasurable K, hV]

theorem const_sum0 (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (K : ℝ) (a : Fin n → ℝ) (b : ℝ) :
    MemLp (fun z : Fin n → E2 => K + ∑ i, H (a i) b 0 0 (z i)) 2 (noiseLaw S₁ S₂ ρ n) ∧
    ∫ z, (K + ∑ i, H (a i) b 0 0 (z i)) ∂(noiseLaw S₁ S₂ ρ n) = K + n * (b * (1 / S₁)) ∧
    variance (fun z : Fin n → E2 => K + ∑ i, H (a i) b 0 0 (z i)) (noiseLaw S₁ S₂ ρ n) =
      1 / S₁ * ∑ i, a i ^ 2 + n * (2 * b ^ 2 * (1 / S₁) ^ 2) := by
  obtain ⟨hm, hE, hV⟩ := const_sum S₁ S₂ ρ hS₁ hS₂ hρ n K a (fun _ => 0) b 0
  refine ⟨hm, ?_, ?_⟩
  · rw [hE]
    ring
  · rw [hV]
    simp

theorem const_sum1 (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (K : ℝ) (a : Fin n → ℝ) (b : ℝ) :
    MemLp (fun z : Fin n → E2 => K + ∑ i, H 0 0 (a i) b (z i)) 2 (noiseLaw S₁ S₂ ρ n) ∧
    ∫ z, (K + ∑ i, H 0 0 (a i) b (z i)) ∂(noiseLaw S₁ S₂ ρ n) = K + n * (b * (1 / S₂)) ∧
    variance (fun z : Fin n → E2 => K + ∑ i, H 0 0 (a i) b (z i)) (noiseLaw S₁ S₂ ρ n) =
      1 / S₂ * ∑ i, a i ^ 2 + n * (2 * b ^ 2 * (1 / S₂) ^ 2) := by
  obtain ⟨hm, hE, hV⟩ := const_sum S₁ S₂ ρ hS₁ hS₂ hρ n K (fun _ => 0) a 0 b
  refine ⟨hm, ?_, ?_⟩
  · rw [hE]
    ring
  · rw [hV]
    simp

/-! ### Further scalar identities -/

theorem log_C2 (S α : ℝ) (hS : 0 < S) (hα : 0 < α) :
    Real.log (1 + (1 - α) * S / (1 + α * S)) = Real.log (1 + S) - Real.log (1 + α * S) := by
  have h1 : (0 : ℝ) < 1 + α * S := by positivity
  have h : 1 + (1 - α) * S / (1 + α * S) = (1 + S) / (1 + α * S) := by
    field_simp
    ring
  rw [h, Real.log_div (by positivity) h1.ne']

theorem alg_cov (S₁ S₂ α ρ N : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hα : 0 < α) :
    ρ / √(S₁ * S₂) * (1 / (α + 1 / S₁) * (1 / (1 + 1 / S₂)) * 0 +
          1 / (α + 1 / S₁) * (1 / (1 + 1 / S₂) - 1 / (α + 1 / S₂)) * (N * α)) +
        N * (2 * (1 / (2 * (α + 1 / S₁)) - 1 / (2 * (1 / S₁))) *
          (1 / (2 * (1 + 1 / S₂)) - 1 / (2 * (α + 1 / S₂))) * (ρ / √(S₁ * S₂)) ^ 2) =
      N * V₁₂ S₁ S₂ α ρ := by
  have hr : 0 < √(S₁ * S₂) := Real.sqrt_pos.2 (by positivity)
  have hr2 : √(S₁ * S₂) ^ 2 = S₁ * S₂ := Real.sq_sqrt (by positivity)
  have hsq : √(S₂ / S₁) = S₂ / √(S₁ * S₂) := by
    refine eq_div_of_mul_eq hr.ne' ?_
    rw [← Real.sqrt_mul (by positivity)]
    have : S₂ / S₁ * (S₁ * S₂) = S₂ ^ 2 := by
      field_simp
    rw [this]
    exact Real.sqrt_sq hS₂.le
  have hk2 : (ρ / √(S₁ * S₂)) ^ 2 = ρ ^ 2 / (S₁ * S₂) := by rw [div_pow, hr2]
  have d1 : α + 1 / S₁ ≠ 0 := by positivity
  have d2 : α + 1 / S₂ ≠ 0 := by positivity
  have d3 : 1 + 1 / S₂ ≠ 0 := by positivity
  have d4 : α * S₁ + 1 ≠ 0 := by positivity
  have d5 : α * S₂ + 1 ≠ 0 := by positivity
  have d6 : S₂ + 1 ≠ 0 := by positivity
  have I1 : 1 / (α + 1 / S₁) * (1 / (1 + 1 / S₂) - 1 / (α + 1 / S₂)) * (N * α) =
      -2 * S₂ * N * (α * S₁ * (α * S₂ + 2) / (2 * (α * S₁ + 1) * (α * S₂ + 1)) -
        α * S₁ * (S₂ + 2) / (2 * (α * S₁ + 1) * (S₂ + 1))) := by
    field_simp
    ring
  have I2 : N * (2 * (1 / (2 * (α + 1 / S₁)) - 1 / (2 * (1 / S₁))) *
        (1 / (2 * (1 + 1 / S₂)) - 1 / (2 * (α + 1 / S₂)))) / (S₁ * S₂) =
      N * (α * S₁ * (α * S₂ + 2) / (2 * (α * S₁ + 1) * (α * S₂ + 1)) -
        α * S₁ * (S₂ + 2) / (2 * (α * S₁ + 1) * (S₂ + 1))) := by
    field_simp
    ring
  unfold V₁₂ crossDispersion
  rw [hsq, hk2]
  linear_combination (ρ / √(S₁ * S₂)) * I1 + ρ ^ 2 * I2

/-! ### The moment identities (55)–(56) -/

theorem moments (S₁ S₂ : ℝ) (hS₂ : 0 < S₂) (hS : S₂ < S₁) :
    ∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v →
        (∫ z, info₀ S₁ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₀ S₁ α ∧
          variance (info₀ S₁ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₀ S₁ α) ∧
        (∫ z, info₁ S₁ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₁ S₁ α ∧
          variance (info₁ S₁ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₁ S₁ α) ∧
        (∫ z, info₂ S₂ α u v z ∂(noiseLaw S₁ S₂ ρ n) = n * C₂ S₂ α ∧
          variance (info₂ S₂ α u v) (noiseLaw S₁ S₂ ρ n) = n * V₂ S₂ α) ∧
        covariance (info₁ S₁ α u v) (info₂ S₂ α u v) (noiseLaw S₁ S₂ ρ n) =
          n * V₁₂ S₁ S₂ α ρ := by
  intro n _ α hα ρ hρ u v huv
  obtain ⟨hu, hv, huv0⟩ := huv
  have hS₁ : 0 < S₁ := hS₂.trans hS
  have hα0 : 0 < α := hα.1
  have huvn : ‖u + v‖ ^ 2 = n := by
    rw [norm_add_sq_real, hu, hv, huv0]
    ring
  -- `ι₀`
  have e0 : info₀ S₁ α u v = fun z =>
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * (1 + 1 / S₁)) -
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α) + ‖u + v‖ ^ 2 / (2 * (1 + 1 / S₁))) +
        ∑ i, H (1 / (1 + 1 / S₁) * u i +
              (1 / (1 + 1 / S₁) - 1 / GaussianBCSecondOrder.condVar S₁ α) * v i)
            (1 / (2 * (1 + 1 / S₁)) - 1 / (2 * GaussianBCSecondOrder.condVar S₁ α)) 0 0 (z i) := by
    funext z
    unfold info₀
    rw [infoX_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [H]
  -- `ι₂`
  have e2 : info₂ S₂ α u v = fun z =>
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₂ α) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * (1 + 1 / S₂)) -
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₂ α) + ‖u + v‖ ^ 2 / (2 * (1 + 1 / S₂))) +
        ∑ i, H 0 0 (1 / (1 + 1 / S₂) * u i +
              (1 / (1 + 1 / S₂) - 1 / GaussianBCSecondOrder.condVar S₂ α) * v i)
            (1 / (2 * (1 + 1 / S₂)) - 1 / (2 * GaussianBCSecondOrder.condVar S₂ α)) (z i) := by
    funext z
    unfold info₂
    rw [infoX_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [H]
  -- `ι₁`
  have e1 : info₁ S₁ α u v = fun z =>
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * (1 / S₁)) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α)) +
        ∑ i, H (1 / GaussianBCSecondOrder.condVar S₁ α * v i)
          (1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁))) 0 0 (z i) := by
    funext z
    exact info₁_eq S₁ α u v z
  obtain ⟨m0, Em0, W0⟩ := const_sum0 S₁ S₂ ρ hS₁ hS₂ hρ n
    (-((n : ℝ) / 2) * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * (1 + 1 / S₁)) -
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α) + ‖u + v‖ ^ 2 / (2 * (1 + 1 / S₁)))
    (fun i => 1 / (1 + 1 / S₁) * u i +
              (1 / (1 + 1 / S₁) - 1 / GaussianBCSecondOrder.condVar S₁ α) * v i)
    (1 / (2 * (1 + 1 / S₁)) - 1 / (2 * GaussianBCSecondOrder.condVar S₁ α))
  obtain ⟨m2, Em2, W2⟩ := const_sum1 S₁ S₂ ρ hS₁ hS₂ hρ n
    (-((n : ℝ) / 2) * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₂ α) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * (1 + 1 / S₂)) -
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₂ α) + ‖u + v‖ ^ 2 / (2 * (1 + 1 / S₂)))
    (fun i => 1 / (1 + 1 / S₂) * u i +
              (1 / (1 + 1 / S₂) - 1 / GaussianBCSecondOrder.condVar S₂ α) * v i)
    (1 / (2 * (1 + 1 / S₂)) - 1 / (2 * GaussianBCSecondOrder.condVar S₂ α))
  obtain ⟨m1, Em1, W1⟩ := const_sum0 S₁ S₂ ρ hS₁ hS₂ hρ n
    (-((n : ℝ) / 2) * Real.log (2 * Real.pi * (1 / S₁)) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α))
    (fun i => 1 / GaussianBCSecondOrder.condVar S₁ α * v i)
    (1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁)))
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · rw [e0]
    refine Em0.trans ?_
    unfold C₀ capacity GaussianBCSecondOrder.condVar
    rw [hv, huvn, log_s S₁ α hS₁ hα0, log_T S₁ hS₁]
    linear_combination alg_meanX S₁ α n hS₁ hα0
  · rw [e0]
    refine W0.trans ?_
    rw [sum_sq_comb, hu, hv, huv0]
    unfold V₀ GaussianBCSecondOrder.condVar
    exact alg_varX S₁ α n hS₁ hα0
  · rw [e1]
    refine Em1.trans ?_
    unfold C₁ capacity GaussianBCSecondOrder.condVar
    rw [hv, log_s S₁ α hS₁ hα0, log_inv S₁ hS₁]
    linear_combination alg_mean1 S₁ α n hS₁ hα0
  · rw [e1]
    refine W1.trans ?_
    rw [sum_sq_smul, hv]
    unfold V₁ GaussianBCSecondOrder.condVar
    exact alg_var1 S₁ α n hS₁ hα0
  · rw [e2]
    refine Em2.trans ?_
    unfold C₂ capacity GaussianBCSecondOrder.condVar
    rw [hv, huvn, log_s S₂ α hS₂ hα0, log_T S₂ hS₂, log_C2 S₂ α hS₂ hα0]
    linear_combination alg_meanX S₂ α n hS₂ hα0
  · rw [e2]
    refine W2.trans ?_
    rw [sum_sq_comb, hu, hv, huv0]
    unfold V₂ GaussianBCSecondOrder.condVar
    exact alg_varX S₂ α n hS₂ hα0
  · rw [e1, e2]
    obtain ⟨_, _, W12⟩ := const_sum S₁ S₂ ρ hS₁ hS₂ hρ n
      ((-((n : ℝ) / 2) * Real.log (2 * Real.pi * (1 / S₁)) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α)) +
        (-((n : ℝ) / 2) * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₂ α) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * (1 + 1 / S₂)) -
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₂ α) + ‖u + v‖ ^ 2 / (2 * (1 + 1 / S₂))))
      (fun i => 1 / GaussianBCSecondOrder.condVar S₁ α * v i)
      (fun i => 1 / (1 + 1 / S₂) * u i +
              (1 / (1 + 1 / S₂) - 1 / GaussianBCSecondOrder.condVar S₂ α) * v i)
      (1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁)))
      (1 / (2 * (1 + 1 / S₂)) - 1 / (2 * GaussianBCSecondOrder.condVar S₂ α))
    have hadd := variance_fun_add m1 m2
    have hfun : ∀ (K K' : ℝ) (a a' : Fin n → ℝ) (b b' : ℝ),
        (fun z : Fin n → E2 => (K + ∑ i, H (a i) b 0 0 (z i)) +
          (K' + ∑ i, H 0 0 (a' i) b' (z i))) =
        fun z => (K + K') + ∑ i, H (a i) b (a' i) b' (z i) := by
      intro K K' a a' b b'
      funext z
      have : ∑ i, H (a i) b (a' i) b' (z i) =
          ∑ i, H (a i) b 0 0 (z i) + ∑ i, H 0 0 (a' i) b' (z i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [H]
        ring
      rw [this]
      ring
    rw [hfun, W12, W1, W2, sum_mul_comb, sum_sq_smul, sum_sq_comb, hu, hv, huv0] at hadd
    have halg := alg_cov S₁ S₂ α ρ n hS₁ hS₂ hα0
    unfold GaussianBCSecondOrder.condVar at hadd
    rw [hv]
    unfold GaussianBCSecondOrder.condVar
    linarith

end Mom

namespace BE

open GC Mom

/-! ### The sixth moment of the standard Gaussian -/

theorem hasDerivAt_quintic (c0 c1 c2 c3 c4 c5 t : ℝ) :
    HasDerivAt (fun t : ℝ => c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5)
      (c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * c4 * t ^ 3 + 5 * c5 * t ^ 4) t := by
  have := (((((hasDerivAt_const t c0).fun_add ((hasDerivAt_id' t).const_mul c1)).fun_add
    ((hasDerivAt_pow 2 t).const_mul c2)).fun_add ((hasDerivAt_pow 3 t).const_mul c3)).fun_add
    ((hasDerivAt_pow 4 t).const_mul c4)).fun_add ((hasDerivAt_pow 5 t).const_mul c5)
  exact this.congr_deriv (by norm_num; ring)

theorem deriv_quintic_mul_F (c0 c1 c2 c3 c4 c5 : ℝ) :
    deriv (fun t : ℝ => (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5) *
        Real.exp (t ^ 2 / 2)) =
      fun t => ((c1 + 2 * c2 * t + 3 * c3 * t ^ 2 + 4 * c4 * t ^ 3 + 5 * c5 * t ^ 4) +
        t * (c0 + c1 * t + c2 * t ^ 2 + c3 * t ^ 3 + c4 * t ^ 4 + c5 * t ^ 5)) *
          Real.exp (t ^ 2 / 2) := by
  funext t
  rw [((hasDerivAt_quintic c0 c1 c2 c3 c4 c5 t).fun_mul (hasDerivAt_F t)).deriv]
  ring

theorem G_eq : (fun t : ℝ => Real.exp (t ^ 2 / 2)) =
    fun t => (1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5) * Real.exp (t ^ 2 / 2) := by
  funext t
  ring

theorem q1 : deriv (fun t : ℝ => (1 + 0 * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5) *
      Real.exp (t ^ 2 / 2)) =
    fun t => (0 + 1 * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_quintic_mul_F]
  funext t
  ring

theorem q2 : deriv (fun t : ℝ => (0 + 1 * t + 0 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5) *
      Real.exp (t ^ 2 / 2)) =
    fun t => (1 + 0 * t + 1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_quintic_mul_F]
  funext t
  ring

theorem q3 : deriv (fun t : ℝ => (1 + 0 * t + 1 * t ^ 2 + 0 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5) *
      Real.exp (t ^ 2 / 2)) =
    fun t => (0 + 3 * t + 0 * t ^ 2 + 1 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_quintic_mul_F]
  funext t
  ring

theorem q4 : deriv (fun t : ℝ => (0 + 3 * t + 0 * t ^ 2 + 1 * t ^ 3 + 0 * t ^ 4 + 0 * t ^ 5) *
      Real.exp (t ^ 2 / 2)) =
    fun t => (3 + 0 * t + 6 * t ^ 2 + 0 * t ^ 3 + 1 * t ^ 4 + 0 * t ^ 5) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_quintic_mul_F]
  funext t
  ring

theorem q5 : deriv (fun t : ℝ => (3 + 0 * t + 6 * t ^ 2 + 0 * t ^ 3 + 1 * t ^ 4 + 0 * t ^ 5) *
      Real.exp (t ^ 2 / 2)) =
    fun t => (0 + 15 * t + 0 * t ^ 2 + 10 * t ^ 3 + 0 * t ^ 4 + 1 * t ^ 5) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_quintic_mul_F]
  funext t
  ring

theorem q6 : deriv (fun t : ℝ => (0 + 15 * t + 0 * t ^ 2 + 10 * t ^ 3 + 0 * t ^ 4 + 1 * t ^ 5) *
      Real.exp (t ^ 2 / 2)) =
    fun t => (15 + 45 * t ^ 2 + 15 * t ^ 4 + t ^ 6) * Real.exp (t ^ 2 / 2) := by
  rw [deriv_quintic_mul_F]
  funext t
  ring

theorem mom_six : mom 6 = 15 := by
  rw [mom_eq_iteratedDeriv, G_eq, show (6 : ℕ) = 0 + 1 + 1 + 1 + 1 + 1 + 1 from rfl]
  simp only [iteratedDeriv_succ', iteratedDeriv_zero, q1, q2, q3, q4, q5, q6]
  simp

/-! ### Polynomial integrals against one standard Gaussian -/

/-- A polynomial of degree at most six, given by its coefficients. -/
noncomputable def poly1 (co : Fin 7 → ℝ) (x : ℝ) : ℝ := ∑ k : Fin 7, co k * x ^ (k : ℕ)

theorem integrable_poly1 (co : Fin 7 → ℝ) : Integrable (poly1 co) (gaussianReal 0 1) := by
  change Integrable (fun x : ℝ => ∑ k : Fin 7, co k * x ^ (k : ℕ)) (gaussianReal 0 1)
  exact integrable_finsetSum _ fun k _ => (integrable_pow _).const_mul _

theorem integral_poly1 (co : Fin 7 → ℝ) :
    ∫ x, poly1 co x ∂(gaussianReal 0 1) = ∑ k : Fin 7, co k * mom k := by
  unfold poly1
  rw [integral_finsetSum _ (fun k _ => (integrable_pow _).const_mul _)]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [integral_const_mul]
  rfl

/-! ### The centred linear-plus-quadratic function of one standard Gaussian -/

/-- `p x + r (x² - 1)`. -/
def hq (p r x : ℝ) : ℝ := p * x + r * (x ^ 2 - 1)

theorem measurable_hq (p r : ℝ) : Measurable (hq p r) := by
  unfold hq
  fun_prop

theorem hq_eq_poly (p r : ℝ) : hq p r = poly1 ![-r, p, r, 0, 0, 0, 0] := by
  funext x
  simp [hq, poly1, Fin.sum_univ_seven]
  ring

theorem hq_sq_eq_poly (p r : ℝ) :
    (fun x => hq p r x ^ 2) = poly1 ![r ^ 2, -(2 * p * r), p ^ 2 - 2 * r ^ 2, 2 * p * r, r ^ 2, 0, 0] := by
  funext x
  simp [hq, poly1, Fin.sum_univ_seven]
  ring

theorem integral_hq (p r : ℝ) : ∫ x, hq p r x ∂(gaussianReal 0 1) = 0 := by
  rw [hq_eq_poly, integral_poly1]
  simp [Fin.sum_univ_seven, mom_zero, mom_one, mom_two]

theorem integral_hq_sq (p r : ℝ) :
    ∫ x, hq p r x ^ 2 ∂(gaussianReal 0 1) = p ^ 2 + 2 * r ^ 2 := by
  rw [hq_sq_eq_poly, integral_poly1]
  simp [Fin.sum_univ_seven, mom_zero, mom_one, mom_two, mom_three, mom_four]
  ring

/-- Pointwise domination of `|h|³` by an even polynomial. -/
theorem abs_hq_cube_le (p r x : ℝ) :
    |hq p r x| ^ 3 ≤ poly1 ![4 * |r| ^ 3, 0, 2 * |p| ^ 3 + 12 * |r| ^ 3, 0,
      2 * |p| ^ 3 + 12 * |r| ^ 3, 0, 4 * |r| ^ 3] x := by
  have hP : 0 ≤ |p| ^ 3 := by positivity
  have hR : 0 ≤ |r| ^ 3 := by positivity
  have h1 : |hq p r x| ≤ |p| * |x| + |r| * |x ^ 2 - 1| := by
    unfold hq
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
  have hA : 0 ≤ |p| * |x| := by positivity
  have hB : 0 ≤ |r| * |x ^ 2 - 1| := by positivity
  have h2 : |hq p r x| ^ 3 ≤ (|p| * |x| + |r| * |x ^ 2 - 1|) ^ 3 :=
    pow_le_pow_left₀ (abs_nonneg _) h1 3
  have h3 : (|p| * |x| + |r| * |x ^ 2 - 1|) ^ 3 ≤
      4 * ((|p| * |x|) ^ 3 + (|r| * |x ^ 2 - 1|) ^ 3) := by
    nlinarith [mul_nonneg (add_nonneg hA hB) (sq_nonneg (|p| * |x| - |r| * |x ^ 2 - 1|))]
  have h4 : |x| ^ 3 ≤ (x ^ 2 + x ^ 4) / 2 := by
    have hx : |x| ≤ (1 + x ^ 2) / 2 := by nlinarith [sq_nonneg (|x| - 1), sq_abs x]
    have hx2 : |x| ^ 3 = |x| * x ^ 2 := by
      rw [← sq_abs x]
      ring
    rw [hx2]
    nlinarith [sq_nonneg x, mul_le_mul_of_nonneg_right hx (sq_nonneg x)]
  have h5 : |x ^ 2 - 1| ^ 3 ≤ (x ^ 2 + 1) ^ 3 := by
    refine pow_le_pow_left₀ (abs_nonneg _) ?_ 3
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg x]
  have h6 : (|p| * |x|) ^ 3 ≤ |p| ^ 3 * ((x ^ 2 + x ^ 4) / 2) := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h4 hP
  have h7 : (|r| * |x ^ 2 - 1|) ^ 3 ≤ |r| ^ 3 * (x ^ 2 + 1) ^ 3 := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_left h5 hR
  have e : poly1 ![4 * |r| ^ 3, 0, 2 * |p| ^ 3 + 12 * |r| ^ 3, 0,
      2 * |p| ^ 3 + 12 * |r| ^ 3, 0, 4 * |r| ^ 3] x =
      4 * (|p| ^ 3 * ((x ^ 2 + x ^ 4) / 2) + |r| ^ 3 * (x ^ 2 + 1) ^ 3) := by
    simp [poly1, Fin.sum_univ_seven]
    ring
  rw [e]
  linarith

theorem integrable_abs_hq_cube (p r : ℝ) :
    Integrable (fun x => |hq p r x| ^ 3) (gaussianReal 0 1) := by
  refine (integrable_poly1 ![4 * |r| ^ 3, 0, 2 * |p| ^ 3 + 12 * |r| ^ 3, 0,
      2 * |p| ^ 3 + 12 * |r| ^ 3, 0, 4 * |r| ^ 3]).mono' ((measurable_hq p r).abs.pow_const 3).aestronglyMeasurable
    (ae_of_all _ fun x => ?_)
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact abs_hq_cube_le p r x

theorem integral_abs_hq_cube_le (p r : ℝ) :
    ∫ x, |hq p r x| ^ 3 ∂(gaussianReal 0 1) ≤ 8 * |p| ^ 3 + 112 * |r| ^ 3 := by
  refine (integral_mono (integrable_abs_hq_cube p r) (integrable_poly1 ![4 * |r| ^ 3, 0, 2 * |p| ^ 3 + 12 * |r| ^ 3, 0,
      2 * |p| ^ 3 + 12 * |r| ^ 3, 0, 4 * |r| ^ 3])
    (fun x => abs_hq_cube_le p r x)).trans (le_of_eq ?_)
  rw [integral_poly1]
  simp [Fin.sum_univ_seven, mom_zero, mom_two, mom_four, mom_six]
  ring

/-- The Lyapunov ratio of `h` is bounded by an absolute constant. -/
theorem third_moment_bound (p r τ : ℝ) (hτ : 0 < τ) (hτ2 : τ ^ 2 = p ^ 2 + 2 * r ^ 2) :
    ∫ x, |hq p r x| ^ 3 ∂(gaussianReal 0 1) ≤ 64 * τ ^ 3 := by
  refine (integral_abs_hq_cube_le p r).trans ?_
  have hp : |p| ≤ τ := by
    refine abs_le_of_sq_le_sq' ?_ hτ.le |>.2 |> fun h => abs_le.2 ⟨by nlinarith [sq_nonneg r], h⟩
    nlinarith [sq_nonneg r]
  have hr : |r| ≤ τ := by
    rw [abs_le]
    constructor <;> nlinarith [sq_nonneg p, sq_nonneg r, sq_nonneg (r - τ), sq_nonneg (r + τ)]
  have hr2 : |r| ^ 2 ≤ τ ^ 2 / 2 := by
    rw [sq_abs]
    nlinarith [sq_nonneg p]
  have hp3 : |p| ^ 3 ≤ τ ^ 3 := pow_le_pow_left₀ (abs_nonneg _) hp 3
  have hr3 : |r| ^ 3 ≤ τ ^ 3 / 2 := by
    have : |r| ^ 3 = |r| * |r| ^ 2 := by ring
    rw [this]
    nlinarith [mul_le_mul hr hr2 (sq_nonneg _) hτ.le]
  linarith

/-! ### An infinite sequence of independent standard Gaussians -/

/-- The law of an infinite sequence of independent standard Gaussians. -/
noncomputable def PN : Measure (ℕ → ℝ) := Measure.infinitePi fun _ => gaussianReal 0 1

instance : IsProbabilityMeasure PN := by
  unfold PN
  infer_instance

/-- The first `n` coordinates of a sequence. -/
def firstN (n : ℕ) (ω : ℕ → ℝ) : Fin n → ℝ := fun i => ω i

theorem measurable_firstN (n : ℕ) : Measurable (firstN n) := by
  unfold firstN
  exact measurable_pi_iff.2 fun i => measurable_pi_apply _

theorem map_firstN (n : ℕ) :
    PN.map (firstN n) = Measure.pi (fun _ : Fin n => gaussianReal 0 1) := by
  symm
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.map_apply (measurable_firstN n) (MeasurableSet.univ_pi hs)]
  have hset : firstN n ⁻¹' (Set.pi univ s) =
      Set.pi (↑(Finset.range n)) (fun k => if h : k < n then s ⟨k, h⟩ else univ) := by
    ext ω
    constructor
    · intro h k hk
      have hk' : k < n := Finset.mem_range.1 (Finset.mem_coe.1 hk)
      change ω k ∈ (if h : k < n then s ⟨k, h⟩ else univ)
      rw [dif_pos hk']
      exact h ⟨k, hk'⟩ (mem_univ _)
    · intro h i _
      have h2 : ω i ∈ (if h : (i : ℕ) < n then s ⟨i, h⟩ else univ) :=
        h i (Finset.mem_coe.2 (Finset.mem_range.2 i.2))
      rw [dif_pos i.2] at h2
      exact h2
  rw [hset]
  unfold PN
  have key := Measure.infinitePi_pi (μ := fun _ : ℕ => gaussianReal 0 1) (s := Finset.range n)
    (t := fun k => if h : k < n then s ⟨k, h⟩ else univ) (fun k _ => by
      split_ifs
      · exact hs _
      · exact MeasurableSet.univ)
  refine key.trans ?_
  rw [Finset.prod_range]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [dif_pos i.2]

/-! ### Berry–Esseen for sums of centred linear-plus-quadratic Gaussian terms -/

theorem engine (n : ℕ) (hn : 0 < n) (p r τ : ℝ) (hτ : 0 < τ) (hτ2 : τ ^ 2 = p ^ 2 + 2 * r ^ 2)
    (y : ℝ) :
    |(Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real {g | ∑ i, hq p r (g i) ≤ y} -
        Phi (y / (τ * √n))| ≤ 192 / √n := by
  have hsn : 0 < √(n : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hn)
  have hindep : iIndepFun (fun (i : ℕ) (ω : ℕ → ℝ) => hq p r (ω i)) PN :=
    iIndepFun_infinitePi (P := fun _ : ℕ => gaussianReal 0 1) (X := fun _ => hq p r)
      (fun _ => measurable_hq p r)
  have hmp : ∀ i : ℕ, MeasurePreserving (Function.eval i) PN (gaussianReal 0 1) := fun i =>
    measurePreserving_eval_infinitePi (fun _ : ℕ => gaussianReal 0 1) i
  have hmap : ∀ i : ℕ, PN.map (fun ω : ℕ → ℝ => hq p r (ω i)) =
      (gaussianReal 0 1).map (hq p r) := fun i => by
    have : (fun ω : ℕ → ℝ => hq p r (ω i)) = hq p r ∘ Function.eval i := rfl
    rw [this, ← Measure.map_map (measurable_hq p r) (measurable_pi_apply i), (hmp i).map_eq]
  have hident : ∀ i : ℕ, IdentDistrib (fun ω : ℕ → ℝ => hq p r (ω i))
      (fun ω : ℕ → ℝ => hq p r (ω 0)) PN PN := fun i =>
    ⟨((measurable_hq p r).comp (measurable_pi_apply i)).aemeasurable,
      ((measurable_hq p r).comp (measurable_pi_apply 0)).aemeasurable, by rw [hmap i, hmap 0]⟩
  have hI : ∀ F : ℝ → ℝ, Measurable F →
      ∫ ω : ℕ → ℝ, F (ω 0) ∂PN = ∫ x, F x ∂(gaussianReal 0 1) := fun F hF => by
    conv_rhs => rw [← (hmp 0).map_eq]
    rw [integral_map (measurable_pi_apply 0).aemeasurable hF.aestronglyMeasurable]
  have h3 : Integrable (fun ω : ℕ → ℝ => |hq p r (ω 0)| ^ 3) PN := by
    have h := integrable_abs_hq_cube p r
    rw [← (hmp 0).map_eq] at h
    exact (integrable_map_measure ((measurable_hq p r).abs.pow_const 3).aestronglyMeasurable
      (measurable_pi_apply 0).aemeasurable).1 h
  have hmean : ∫ ω : ℕ → ℝ, hq p r (ω 0) ∂PN = 0 := by
    rw [hI (hq p r) (measurable_hq p r), integral_hq]
  have hvar : ∫ ω : ℕ → ℝ, hq p r (ω 0) ^ 2 ∂PN = τ ^ 2 := by
    rw [hI (fun x => hq p r x ^ 2) ((measurable_hq p r).pow_const 2), integral_hq_sq, hτ2]
  have hρ : ∫ ω : ℕ → ℝ, |hq p r (ω 0)| ^ 3 ∂PN ≤ 64 * τ ^ 3 := by
    rw [hI (fun x => |hq p r x| ^ 3) ((measurable_hq p r).abs.pow_const 3)]
    exact third_moment_bound p r τ hτ hτ2
  have hbe := BerryEsseenFeller.berry_esseen hindep hident hτ h3 hmean hvar rfl n hn
    (y / (τ * √n))
  have hmS : Measurable (fun ω : ℕ → ℝ => (∑ i ∈ Finset.range n, hq p r (ω i)) / (τ * √(n : ℝ))) :=
    (Finset.measurable_sum _ fun i _ => (measurable_hq p r).comp (measurable_pi_apply i)).div_const _
  have : IsProbabilityMeasure (PN.map
      (fun ω : ℕ → ℝ => (∑ i ∈ Finset.range n, hq p r (ω i)) / (τ * √(n : ℝ)))) :=
    Measure.isProbabilityMeasure_map hmS.aemeasurable
  rw [cdf_eq_real, cdf_eq_real, map_measureReal_apply hmS measurableSet_Iic] at hbe
  have hset : (fun ω : ℕ → ℝ => (∑ i ∈ Finset.range n, hq p r (ω i)) / (τ * √(n : ℝ))) ⁻¹'
      Iic (y / (τ * √n)) = firstN n ⁻¹' {g | ∑ i, hq p r (g i) ≤ y} := by
    ext ω
    simp only [mem_preimage, mem_Iic, mem_ofPred_eq, firstN]
    rw [div_le_div_iff_of_pos_right (by positivity), Finset.sum_range]
  have hA : MeasurableSet {g : Fin n → ℝ | ∑ i, hq p r (g i) ≤ y} :=
    measurableSet_le (Finset.measurable_sum _ fun i _ =>
      (measurable_hq p r).comp (measurable_pi_apply i)) measurable_const
  rw [hset, ← map_measureReal_apply (measurable_firstN n) hA, map_firstN] at hbe
  refine hbe.trans ?_
  have hτ3 : 0 < τ ^ 3 := by positivity
  rw [div_le_div_iff₀ (by positivity) hsn]
  have hnn := integral_nonneg (μ := PN) (f := fun ω : ℕ → ℝ => |hq p r (ω 0)| ^ 3)
    (fun ω => by positivity)
  nlinarith [mul_le_mul_of_nonneg_right hρ hsn.le]

/-! ### Rotation invariance -/

/-- The law of `⟨a, g⟩ + r ‖g‖²` under the standard Gaussian depends on `a` only through `‖a‖`. -/
theorem rot (n : ℕ) (a a' : EuclideanSpace ℝ (Fin n)) (hnorm : ‖a‖ = ‖a'‖) (r c : ℝ) :
    (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
        {g | ∑ i, (a i * g i + r * g i ^ 2) ≤ c} =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
        {g | ∑ i, (a' i * g i + r * g i ^ 2) ≤ c} := by
  have hpre : ∀ w : EuclideanSpace ℝ (Fin n),
      {g : Fin n → ℝ | ∑ i, (w i * g i + r * g i ^ 2) ≤ c} =
        (WithLp.toLp 2) ⁻¹' {y : EuclideanSpace ℝ (Fin n) | inner ℝ w y + r * ‖y‖ ^ 2 ≤ c} := by
    intro w
    ext g
    simp only [mem_ofPred_eq, mem_preimage]
    rw [inner_eq_sum, EuclideanSpace.real_norm_sq_eq, Finset.mul_sum, ← Finset.sum_add_distrib]
  have hSE : ∀ w : EuclideanSpace ℝ (Fin n),
      MeasurableSet {y : EuclideanSpace ℝ (Fin n) | inner ℝ w y + r * ‖y‖ ^ 2 ≤ c} := fun w =>
    measurableSet_le
      (by fun_prop : Continuous fun y : EuclideanSpace ℝ (Fin n) =>
        inner ℝ w y + r * ‖y‖ ^ 2).measurable measurable_const
  have hstd : ∀ w : EuclideanSpace ℝ (Fin n),
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
          ((WithLp.toLp 2) ⁻¹' {y : EuclideanSpace ℝ (Fin n) | inner ℝ w y + r * ‖y‖ ^ 2 ≤ c}) =
        (stdGaussian (EuclideanSpace ℝ (Fin n))).real
          {y | inner ℝ w y + r * ‖y‖ ^ 2 ≤ c} := fun w => by
    rw [← map_pi_eq_stdGaussian, map_measureReal_apply (by fun_prop) (hSE w)]
  rw [hpre a, hpre a', hstd, hstd]
  obtain ⟨R, hR⟩ : ∃ R : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n), R a = a' :=
    ⟨_, Submodule.reflection_sub hnorm⟩
  have hmapR : (stdGaussian (EuclideanSpace ℝ (Fin n))).map R =
      stdGaussian (EuclideanSpace ℝ (Fin n)) := stdGaussian_map R
  have hset : R ⁻¹' {y : EuclideanSpace ℝ (Fin n) | inner ℝ a' y + r * ‖y‖ ^ 2 ≤ c} =
      {y | inner ℝ a y + r * ‖y‖ ^ 2 ≤ c} := by
    ext y
    simp only [mem_preimage, mem_ofPred_eq]
    rw [LinearIsometryEquiv.norm_map, ← hR, LinearIsometryEquiv.inner_map_map]
  conv_rhs => rw [← hmapR]
  rw [map_measureReal_apply R.continuous.measurable (hSE a'), hset]

/-! ### From the noise law to standard Gaussians -/

theorem gaussianReal_scale {v : ℝ} (hv : 0 ≤ v) :
    gaussianReal 0 v.toNNReal = (gaussianReal 0 1).map (fun x => √v * x) := by
  rw [gaussianReal_map_const_mul]
  congr 1
  · simp
  · ext
    simp [Real.sq_sqrt hv, Real.coe_toNNReal v hv]

/-- One coordinate of the noise pairs is a scaled sequence of independent standard Gaussians. -/
theorem map_noise_coord (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (j : Fin 2) (Sj : ℝ) (hSj : 0 < Sj) (hj : noiseCov S₁ S₂ ρ j j = 1 / Sj) :
    (noiseLaw S₁ S₂ ρ n).map (fun z i => z i j) =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).map (fun g i => √(1 / Sj) * g i) := by
  have hPSD : (noiseCov S₁ S₂ ρ).PosSemidef := by
    rw [noiseCov_eq S₁ S₂ ρ hS₁ hS₂ hρ]
    exact M_posSemidef _ _ _
  have h1 : (multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ)).map (fun w => w j) =
      gaussianReal 0 (1 / Sj).toNNReal := by
    have := (measurePreserving_eval_multivariateGaussian (μ := (0 : E2)) hPSD (i := j)).map_eq
    rw [hj] at this
    simpa using this
  have h2 : (gaussianReal 0 1).map (fun x : ℝ => √(1 / Sj) * x) = gaussianReal 0 (1 / Sj).toNNReal :=
    (gaussianReal_scale (by positivity)).symm
  have i1 : ∀ _ : Fin n, SigmaFinite
      ((multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ)).map (fun w => w j)) := fun _ => by
    rw [h1]
    infer_instance
  have i2 : ∀ _ : Fin n, SigmaFinite ((gaussianReal 0 1).map (fun x : ℝ => √(1 / Sj) * x)) :=
    fun _ => by
      rw [h2]
      infer_instance
  have k1 := Measure.pi_map_pi
    (μ := fun _ : Fin n => multivariateGaussian (0 : E2) (noiseCov S₁ S₂ ρ))
    (f := fun (_ : Fin n) (w : E2) => w j) (fun _ => by fun_prop)
  have k2 := Measure.pi_map_pi (μ := fun _ : Fin n => gaussianReal 0 1)
    (f := fun (_ : Fin n) (x : ℝ) => √(1 / Sj) * x) (fun _ => by fun_prop)
  simp_rw [h1] at k1
  simp_rw [h2] at k2
  unfold noiseLaw
  rw [k1, k2]

/-! ### Berry–Esseen for a constant plus a linear-plus-quadratic form of one noise coordinate -/

theorem quadBE (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) (j : Fin 2) (Sj : ℝ) (hSj : 0 < Sj)
    (hj : noiseCov S₁ S₂ ρ j j = 1 / Sj) (a : Fin n → ℝ) (b K A2 V : ℝ) (hA2 : 0 ≤ A2)
    (hsum : ∑ i, a i ^ 2 = n * A2) (hV : 0 < V)
    (hVeq : 1 / Sj * A2 + 2 * (b * (1 / Sj)) ^ 2 = V) (t : ℝ) :
    |(noiseLaw S₁ S₂ ρ n).real {z | K + ∑ i, (a i * z i j + b * z i j ^ 2) ≤ t} -
        Phi ((t - (K + n * (b * (1 / Sj)))) / √(n * V))| ≤ 192 / √n := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hσ2 : √(1 / Sj) ^ 2 = 1 / Sj := Real.sq_sqrt (by positivity)
  -- step 1: pass to standard Gaussians
  have hA : MeasurableSet {x : Fin n → ℝ | K + ∑ i, (a i * x i + b * x i ^ 2) ≤ t} :=
    measurableSet_le (by fun_prop) measurable_const
  have s1 : (noiseLaw S₁ S₂ ρ n).real {z | K + ∑ i, (a i * z i j + b * z i j ^ 2) ≤ t} =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
        {g | ∑ i, (√(1 / Sj) * a i * g i + b * (1 / Sj) * g i ^ 2) ≤ t - K} := by
    have e1 : {z : Fin n → EuclideanSpace ℝ (Fin 2) |
        K + ∑ i, (a i * z i j + b * z i j ^ 2) ≤ t} =
        (fun z i => z i j) ⁻¹' {x : Fin n → ℝ | K + ∑ i, (a i * x i + b * x i ^ 2) ≤ t} := rfl
    rw [e1, ← map_measureReal_apply (by fun_prop) hA,
      map_noise_coord S₁ S₂ ρ hS₁ hS₂ hρ n j Sj hSj hj, map_measureReal_apply (by fun_prop) hA]
    congr 1
    ext g
    simp only [mem_preimage, mem_ofPred_eq]
    have : ∑ i, (a i * (√(1 / Sj) * g i) + b * (√(1 / Sj) * g i) ^ 2) =
        ∑ i, (√(1 / Sj) * a i * g i + b * (1 / Sj) * g i ^ 2) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_pow, hσ2]
      ring
    rw [this]
    constructor <;> intro h <;> linarith
  -- step 2: rotate to equal coordinates
  have hpA : √(1 / Sj) ^ 2 * A2 = 1 / Sj * A2 := by rw [hσ2]
  have s2 : (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
        {g | ∑ i, (√(1 / Sj) * a i * g i + b * (1 / Sj) * g i ^ 2) ≤ t - K} =
      (Measure.pi (fun _ : Fin n => gaussianReal 0 1)).real
        {g | ∑ i, (√(1 / Sj) * √A2 * g i + b * (1 / Sj) * g i ^ 2) ≤ t - K} := by
    have hnorm : ‖(WithLp.toLp 2 (fun i => √(1 / Sj) * a i) : EuclideanSpace ℝ (Fin n))‖ =
        ‖(WithLp.toLp 2 (fun _ => √(1 / Sj) * √A2) : EuclideanSpace ℝ (Fin n))‖ := by
      rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
        EuclideanSpace.real_norm_sq_eq]
      simp only [mul_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Real.sq_sqrt hA2]
      rw [← Finset.mul_sum, hsum]
      ring
    exact rot n _ _ hnorm (b * (1 / Sj)) (t - K)
  -- step 3: centre and apply the engine
  have hτ : 0 < √V := Real.sqrt_pos.2 hV
  have hτ2 : √V ^ 2 = (√(1 / Sj) * √A2) ^ 2 + 2 * (b * (1 / Sj)) ^ 2 := by
    rw [Real.sq_sqrt hV.le, mul_pow, hσ2, Real.sq_sqrt hA2, hVeq]
  have s3 : {g : Fin n → ℝ |
        ∑ i, (√(1 / Sj) * √A2 * g i + b * (1 / Sj) * g i ^ 2) ≤ t - K} =
      {g | ∑ i, hq (√(1 / Sj) * √A2) (b * (1 / Sj)) (g i) ≤ t - (K + n * (b * (1 / Sj)))} := by
    ext g
    simp only [mem_ofPred_eq]
    have : ∑ i, hq (√(1 / Sj) * √A2) (b * (1 / Sj)) (g i) =
        ∑ i, (√(1 / Sj) * √A2 * g i + b * (1 / Sj) * g i ^ 2) - n * (b * (1 / Sj)) := by
      have hc : ∑ _i : Fin n, b * (1 / Sj) = n * (b * (1 / Sj)) := by simp
      rw [← hc, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold hq
      ring
    rw [this]
    constructor <;> intro h <;> linarith
  have hsqrt : √(n * V) = √V * √n := by
    rw [mul_comm, Real.sqrt_mul hV.le]
  rw [s1, s2, s3, hsqrt]
  exact engine n hn _ _ (√V) hτ hτ2 _

/-- Berry–Esseen for the common form of `ι₀` (receiver 1) and `ι₂` (receiver 2). -/
theorem beX (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) (j : Fin 2) (S : ℝ) (hS : 0 < S)
    (hj : noiseCov S₁ S₂ ρ j j = 1 / S) (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (u v : EuclideanSpace ℝ (Fin n)) (hu : ‖u‖ ^ 2 = n * (1 - α)) (hv : ‖v‖ ^ 2 = n * α)
    (huv0 : inner ℝ u v = 0) (t : ℝ) :
    |(noiseLaw S₁ S₂ ρ n).real
          {z | logGaussianDensity n (GaussianBCSecondOrder.condVar S α) (u + v + noiseVec j z - u) -
            logGaussianDensity n (1 + 1 / S) (u + v + noiseVec j z) ≤ t} -
        Phi ((t - n * (capacity S - capacity (α * S))) /
          √(n * (dispersion S + dispersion (α * S) - 2 * crossDispersion (α * S) S)))| ≤
      192 / √n := by
  obtain ⟨hα0, hα1⟩ := hα
  have huvn : ‖u + v‖ ^ 2 = n := by
    rw [norm_add_sq_real, hu, hv, huv0]
    ring
  simp_rw [infoX_eq (GaussianBCSecondOrder.condVar S α) (1 + 1 / S) j u v]
  have hA2 : 0 ≤ (1 / (1 + 1 / S)) ^ 2 * (1 - α) +
      (1 / (1 + 1 / S) - 1 / GaussianBCSecondOrder.condVar S α) ^ 2 * α :=
    add_nonneg (mul_nonneg (sq_nonneg _) (by linarith)) (mul_nonneg (sq_nonneg _) hα0.le)
  have hsum : ∑ i, (1 / (1 + 1 / S) * u i +
      (1 / (1 + 1 / S) - 1 / GaussianBCSecondOrder.condVar S α) * v i) ^ 2 =
      n * ((1 / (1 + 1 / S)) ^ 2 * (1 - α) +
        (1 / (1 + 1 / S) - 1 / GaussianBCSecondOrder.condVar S α) ^ 2 * α) := by
    rw [sum_sq_comb, hu, hv, huv0]
    ring
  have hVeq : 1 / S * ((1 / (1 + 1 / S)) ^ 2 * (1 - α) +
        (1 / (1 + 1 / S) - 1 / GaussianBCSecondOrder.condVar S α) ^ 2 * α) +
      2 * ((1 / (2 * (1 + 1 / S)) - 1 / (2 * GaussianBCSecondOrder.condVar S α)) * (1 / S)) ^ 2 =
      dispersion S + dispersion (α * S) - 2 * crossDispersion (α * S) S := by
    unfold GaussianBCSecondOrder.condVar
    linear_combination alg_varX S α 1 hS hα0
  have hV : 0 < dispersion S + dispersion (α * S) - 2 * crossDispersion (α * S) S := by
    rw [← hVeq]
    have h1 : 0 < 1 / S * ((1 / (1 + 1 / S)) ^ 2 * (1 - α)) :=
      mul_pos (by positivity) (mul_pos (by positivity) (by linarith))
    have h2 : 0 ≤ 1 / S * ((1 / (1 + 1 / S) - 1 / GaussianBCSecondOrder.condVar S α) ^ 2 * α) :=
      mul_nonneg (by positivity) (mul_nonneg (sq_nonneg _) hα0.le)
    have h3 : 0 ≤ 2 * ((1 / (2 * (1 + 1 / S)) -
        1 / (2 * GaussianBCSecondOrder.condVar S α)) * (1 / S)) ^ 2 := by positivity
    nlinarith
  have hmean : (-((n : ℝ) / 2) * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S α) +
        (n : ℝ) / 2 * Real.log (2 * Real.pi * (1 + 1 / S)) -
        ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S α) + ‖u + v‖ ^ 2 / (2 * (1 + 1 / S))) +
      n * ((1 / (2 * (1 + 1 / S)) - 1 / (2 * GaussianBCSecondOrder.condVar S α)) * (1 / S)) =
      n * (capacity S - capacity (α * S)) := by
    unfold capacity GaussianBCSecondOrder.condVar
    rw [hv, huvn, log_s S α hS hα0, log_T S hS]
    linear_combination alg_meanX S α n hS hα0
  have h := quadBE S₁ S₂ ρ hS₁ hS₂ hρ n hn j S hS hj
    (fun i => 1 / (1 + 1 / S) * u i +
      (1 / (1 + 1 / S) - 1 / GaussianBCSecondOrder.condVar S α) * v i)
    (1 / (2 * (1 + 1 / S)) - 1 / (2 * GaussianBCSecondOrder.condVar S α))
    (-((n : ℝ) / 2) * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S α) +
        (n : ℝ) / 2 * Real.log (2 * Real.pi * (1 + 1 / S)) -
        ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S α) + ‖u + v‖ ^ 2 / (2 * (1 + 1 / S)))
    _ _ hA2 hsum hV hVeq t
  rw [hmean] at h
  exact h

/-- Berry–Esseen for `ι₁`. -/
theorem be1 (S₁ S₂ ρ : ℝ) (hS₁ : 0 < S₁) (hS₂ : 0 < S₂) (hρ : ρ ∈ Icc (-1 : ℝ) 1)
    (n : ℕ) (hn : 0 < n) (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1)
    (u v : EuclideanSpace ℝ (Fin n)) (hv : ‖v‖ ^ 2 = n * α) (t : ℝ) :
    |(noiseLaw S₁ S₂ ρ n).real {z | info₁ S₁ α u v z ≤ t} -
        Phi ((t - n * C₁ S₁ α) / √(n * V₁ S₁ α))| ≤ 192 / √n := by
  obtain ⟨hα0, hα1⟩ := hα
  have e : ∀ z : Fin n → E2, info₁ S₁ α u v z =
      (-((n : ℝ) / 2) * Real.log (2 * Real.pi * (1 / S₁)) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α)) +
        ∑ i, (1 / GaussianBCSecondOrder.condVar S₁ α * v i * z i 0 +
          (1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁))) * z i 0 ^ 2) := by
    intro z
    rw [info₁_eq]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by simp [H]
  simp_rw [e]
  have hcV : 0 < GaussianBCSecondOrder.condVar S₁ α := by
    unfold GaussianBCSecondOrder.condVar
    positivity
  have hA2 : 0 ≤ (1 / GaussianBCSecondOrder.condVar S₁ α) ^ 2 * α :=
    mul_nonneg (sq_nonneg _) hα0.le
  have hsum : ∑ i, (1 / GaussianBCSecondOrder.condVar S₁ α * v i) ^ 2 =
      n * ((1 / GaussianBCSecondOrder.condVar S₁ α) ^ 2 * α) := by
    rw [sum_sq_smul, hv]
    ring
  have hVeq : 1 / S₁ * ((1 / GaussianBCSecondOrder.condVar S₁ α) ^ 2 * α) +
      2 * ((1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁))) * (1 / S₁)) ^ 2 =
      V₁ S₁ α := by
    unfold V₁ GaussianBCSecondOrder.condVar
    linear_combination alg_var1 S₁ α 1 hS₁ hα0
  have hV : 0 < V₁ S₁ α := by
    unfold V₁ dispersion
    have : 0 < α * S₁ := mul_pos hα0 hS₁
    positivity
  have hmean : (-((n : ℝ) / 2) * Real.log (2 * Real.pi * (1 / S₁)) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α)) +
      n * ((1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁))) * (1 / S₁)) =
      n * C₁ S₁ α := by
    unfold C₁ capacity GaussianBCSecondOrder.condVar
    rw [hv, log_s S₁ α hS₁ hα0, log_inv S₁ hS₁]
    linear_combination alg_mean1 S₁ α n hS₁ hα0
  have h := quadBE S₁ S₂ ρ hS₁ hS₂ hρ n hn 0 S₁ hS₁ (by simp [noiseCov])
    (fun i => 1 / GaussianBCSecondOrder.condVar S₁ α * v i)
    (1 / (2 * GaussianBCSecondOrder.condVar S₁ α) - 1 / (2 * (1 / S₁)))
    (-((n : ℝ) / 2) * Real.log (2 * Real.pi * (1 / S₁)) +
          (n : ℝ) / 2 * Real.log (2 * Real.pi * GaussianBCSecondOrder.condVar S₁ α) +
          ‖v‖ ^ 2 / (2 * GaussianBCSecondOrder.condVar S₁ α))
    _ _ hA2 hsum hV hVeq t
  rw [hmean] at h
  exact h

/-- The scalar normal approximation (57). -/
theorem scalar_berry_esseen (S₁ S₂ : ℝ) (hS₂ : 0 < S₂) (hS : S₂ < S₁) :
    ∃ B : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v → ∀ t : ℝ,
        |(noiseLaw S₁ S₂ ρ n).real {z | info₀ S₁ α u v z ≤ t} -
            Phi ((t - n * C₀ S₁ α) / Real.sqrt (n * V₀ S₁ α))| ≤ B / Real.sqrt n ∧
        |(noiseLaw S₁ S₂ ρ n).real {z | info₁ S₁ α u v z ≤ t} -
            Phi ((t - n * C₁ S₁ α) / Real.sqrt (n * V₁ S₁ α))| ≤ B / Real.sqrt n ∧
        |(noiseLaw S₁ S₂ ρ n).real {z | info₂ S₂ α u v z ≤ t} -
            Phi ((t - n * C₂ S₂ α) / Real.sqrt (n * V₂ S₂ α))| ≤ B / Real.sqrt n := by
  have hS₁ : 0 < S₁ := hS₂.trans hS
  refine ⟨192, fun n hn α hα ρ hρ u v huv t => ?_⟩
  obtain ⟨hu, hv, huv0⟩ := huv
  have hn0 : 0 < n := by omega
  refine ⟨?_, be1 S₁ S₂ ρ hS₁ hS₂ hρ n hn0 α hα u v hv t, ?_⟩
  · exact beX S₁ S₂ ρ hS₁ hS₂ hρ n hn0 0 S₁ hS₁ (by simp [noiseCov]) α hα u v hu hv huv0 t
  · have h := beX S₁ S₂ ρ hS₁ hS₂ hρ n hn0 1 S₂ hS₂ (by simp [noiseCov]) α hα u v hu hv huv0 t
    have hC : C₂ S₂ α = capacity S₂ - capacity (α * S₂) := by
      unfold C₂ capacity
      rw [log_C2 S₂ α hS₂ hα.1]
      ring
    rw [hC]
    exact h

end BE

end GaussianBCSecondOrder

open GaussianBCSecondOrder GaussianBCSecondOrder.BE

theorem solution (S₁ S₂ : ℝ) (hS₂ : 0 < S₂) (hS : S₂ < S₁) :
    ∃ B : ℝ, ∀ n : ℕ, 3 ≤ n → ∀ α ∈ Set.Ioo (0 : ℝ) 1, ∀ ρ ∈ Set.Icc (-1 : ℝ) 1,
      ∀ u v : EuclideanSpace ℝ (Fin n), IsSuperpositionPair α u v → ∀ t : ℝ,
        |(noiseLaw S₁ S₂ ρ n).real {z | info₀ S₁ α u v z ≤ t} -
            Phi ((t - n * C₀ S₁ α) / Real.sqrt (n * V₀ S₁ α))| ≤ B / Real.sqrt n ∧
        |(noiseLaw S₁ S₂ ρ n).real {z | info₁ S₁ α u v z ≤ t} -
            Phi ((t - n * C₁ S₁ α) / Real.sqrt (n * V₁ S₁ α))| ≤ B / Real.sqrt n ∧
        |(noiseLaw S₁ S₂ ρ n).real {z | info₂ S₂ α u v z ≤ t} -
            Phi ((t - n * C₂ S₂ α) / Real.sqrt (n * V₂ S₂ α))| ≤ B / Real.sqrt n :=
  scalar_berry_esseen S₁ S₂ hS₂ hS
