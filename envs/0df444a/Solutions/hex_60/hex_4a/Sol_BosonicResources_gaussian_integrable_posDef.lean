-- Prove2me | solution 1 for BosonicResources.gaussian_integrable_posDef
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T07:45:21.253883+00:00
-- url     : https://prove2.me/submissions/bf3f8828-1cf6-4ba2-8953-b31cfe61ce09

import Mathlib

open MeasureTheory
open scoped Matrix

/-!
# An integrable Gaussian-type function has a positive definite quadratic form

Solution of `BosonicResources.gaussian_integrable_posDef`: if `A` is real symmetric and `x ↦ exp(−xᵀAx)` is
Lebesgue integrable on `ℝ^ι`, then `A` is positive definite.

* `spectral_real`: the spectral theorem in real matrix form, `A = U diag(λ) Uᵀ` with `U Uᵀ = Uᵀ U = 1`
  and `λ` the eigenvalues of `A`.
* `orth_measurePreserving`, `orth_measurableEmbedding`, `integrable_orth`: the change of variables
  `x = U y` preserves Lebesgue measure on `ι → ℝ` (`|det U| = 1`), hence integrability.
* `quadForm_conj`: the quadratic form of `U diag(λ) Uᵀ`; in the rotated coordinates the integrand is
  the product `∏ᵢ exp(−λᵢ yᵢ²)`.
* The product is integrable and everywhere positive, so its integral is positive; by Fubini for products
  (`integral_fintype_prod_volume_eq_prod`, valid without integrability assumptions) it equals
  `∏ᵢ ∫ exp(−λᵢ t²) dt`, so no factor vanishes, so every factor is integrable
  (a non-integrable function has Bochner integral `0`), so every `λᵢ > 0`
  (`integrable_exp_neg_mul_sq_iff`), so `A` is positive definite
  (`Matrix.IsHermitian.posDef_iff_eigenvalues_pos`).
-/

noncomputable section

/-- Real spectral theorem in matrix form: a symmetric real matrix is `U diag(λ) Uᵀ` with `U` orthogonal. -/
private lemma spectral_real {ι : Type} [Fintype ι] [DecidableEq ι] (A : Matrix ι ι ℝ)
    (hA : A.IsHermitian) :
    ∃ U : Matrix ι ι ℝ, U * Uᵀ = 1 ∧ Uᵀ * U = 1 ∧ A = U * Matrix.diagonal hA.eigenvalues * Uᵀ := by
  refine ⟨(hA.eigenvectorUnitary : Matrix ι ι ℝ), ?_, ?_, ?_⟩
  · have h := Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · have h := Matrix.mem_unitaryGroup_iff'.mp hA.eigenvectorUnitary.2
    rwa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] at h
  · have h := hA.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
      Matrix.conjTranspose_eq_transpose_of_trivial] at h
    simpa using h

/-- The quadratic form of `U diag(d) Uᵀ`. -/
private lemma quadForm_conj {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ) (d : ι → ℝ)
    (x : ι → ℝ) :
    x ⬝ᵥ ((U * Matrix.diagonal d * Uᵀ) *ᵥ x) = ∑ i, d i * ((Uᵀ *ᵥ x) i) ^ 2 := by
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec,
    ← Matrix.mulVec_transpose]
  simp only [dotProduct, Matrix.mulVec_diagonal]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

/-- An orthogonal matrix acts on `ℝ^ι` by a Lebesgue measure preserving map. -/
private lemma orth_measurePreserving {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ)
    (hU : U * Uᵀ = 1) :
    MeasurePreserving (fun y : ι → ℝ => U *ᵥ y) volume volume := by
  have hdet : U.det * U.det = 1 := by
    have h := congrArg Matrix.det hU
    rwa [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at h
  have hne : U.det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet
    exact zero_ne_one hdet
  have habs : |U.det⁻¹| = 1 := by
    have h1 : |U.det| * |U.det| = 1 := by rw [← abs_mul, hdet, abs_one]
    have h2 : |U.det| = 1 := by nlinarith [abs_nonneg U.det]
    rw [abs_inv, h2, inv_one]
  have hmap := Real.map_matrix_volume_pi_eq_smul_volume_pi hne
  rw [habs, ENNReal.ofReal_one, one_smul] at hmap
  have hfun : (fun y : ι → ℝ => U *ᵥ y) = ⇑(Matrix.toLin' U) := by
    funext y
    rw [Matrix.toLin'_apply]
  rw [hfun]
  exact ⟨(Matrix.toLin' U).continuous_of_finiteDimensional.measurable, hmap⟩

/-- An orthogonal matrix acts on `ℝ^ι` by a measurable embedding. -/
private lemma orth_measurableEmbedding {ι : Type} [Fintype ι] [DecidableEq ι] (U : Matrix ι ι ℝ)
    (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1) :
    MeasurableEmbedding (fun y : ι → ℝ => U *ᵥ y) := by
  have hc : ∀ M : Matrix ι ι ℝ, Measurable (fun y : ι → ℝ => M *ᵥ y) := fun M => by
    have hfun : (fun y : ι → ℝ => M *ᵥ y) = ⇑(Matrix.toLin' M) := by
      funext y
      rw [Matrix.toLin'_apply]
    rw [hfun]
    exact (Matrix.toLin' M).continuous_of_finiteDimensional.measurable
  let e : (ι → ℝ) ≃ᵐ (ι → ℝ) :=
    { toFun := fun y => U *ᵥ y
      invFun := fun x => Uᵀ *ᵥ x
      left_inv := fun y => by simp [Matrix.mulVec_mulVec, hU']
      right_inv := fun x => by simp [Matrix.mulVec_mulVec, hU]
      measurable_toFun := hc U
      measurable_invFun := hc Uᵀ }
  exact e.measurableEmbedding

/-- Integrability is invariant under an orthogonal change of variables. -/
private lemma integrable_orth {ι : Type} [Fintype ι] [DecidableEq ι] {E : Type} [NormedAddCommGroup E]
    (U : Matrix ι ι ℝ) (hU : U * Uᵀ = 1) (hU' : Uᵀ * U = 1) (g : (ι → ℝ) → E) :
    Integrable (fun y : ι → ℝ => g (U *ᵥ y)) ↔ Integrable g :=
  (orth_measurePreserving U hU).integrable_comp_emb (orth_measurableEmbedding U hU hU')

theorem solution {ι : Type} [Fintype ι] [DecidableEq ι]
    (A : Matrix ι ι ℝ) (hA : A.IsSymm)
    (hint : Integrable (fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ (A *ᵥ x))))) :
    A.PosDef := by
  have hH : A.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial]
    exact hA
  -- diagonalise: `A = U diag(λ) Uᵀ`; it suffices that all eigenvalues are positive
  obtain ⟨U, hU, hU', hAU⟩ := spectral_real A hH
  rw [hH.posDef_iff_eigenvalues_pos]
  -- the quadratic form in the rotated coordinates `x = U y`
  have hq : ∀ y : ι → ℝ, (U *ᵥ y) ⬝ᵥ (A *ᵥ (U *ᵥ y)) = ∑ i, hH.eigenvalues i * y i ^ 2 := by
    intro y
    have h : (U *ᵥ y) ⬝ᵥ ((U * Matrix.diagonal hH.eigenvalues * Uᵀ) *ᵥ (U *ᵥ y)) =
        ∑ i, hH.eigenvalues i * y i ^ 2 := by
      rw [quadForm_conj, Matrix.mulVec_mulVec, hU', Matrix.one_mulVec]
    rw [← hAU] at h
    exact h
  -- the product of the one-dimensional functions `exp(-λᵢ t²)` is integrable
  have h1 : Integrable (fun y : ι → ℝ => ∏ i, Real.exp (-hH.eigenvalues i * y i ^ 2)) := by
    have h := (integrable_orth U hU hU' (fun x : ι → ℝ => Real.exp (-(x ⬝ᵥ (A *ᵥ x))))).mpr hint
    refine h.congr (Filter.Eventually.of_forall fun y => ?_)
    simp only []
    rw [hq y, ← Real.exp_sum, ← Finset.sum_neg_distrib]
    refine congrArg Real.exp (Finset.sum_congr rfl fun i _ => ?_)
    ring
  -- its integral is positive, since the function is positive everywhere
  have h2 : 0 < ∫ y : ι → ℝ, ∏ i, Real.exp (-hH.eigenvalues i * y i ^ 2) := by
    rw [integral_pos_iff_support_of_nonneg
      (fun y => (Finset.prod_pos fun i _ => Real.exp_pos _).le) h1]
    have hs : Function.support (fun y : ι → ℝ => ∏ i, Real.exp (-hH.eigenvalues i * y i ^ 2)) =
        Set.univ := by
      ext y
      simp only [Function.mem_support, Set.mem_univ, iff_true]
      exact (Finset.prod_pos fun i _ => Real.exp_pos _).ne'
    rw [hs]
    exact isOpen_univ.measure_pos volume Set.univ_nonempty
  -- Fubini: the integral is the product of the one-dimensional integrals, so none of them vanishes
  rw [integral_fintype_prod_volume_eq_prod
    (f := fun i (t : ℝ) => Real.exp (-hH.eigenvalues i * t ^ 2))] at h2
  intro i
  have h3 : (∫ t : ℝ, Real.exp (-hH.eigenvalues i * t ^ 2)) ≠ 0 := by
    intro h0
    exact h2.ne' (Finset.prod_eq_zero (Finset.mem_univ i) h0)
  -- hence each one-dimensional factor is integrable, which forces `λᵢ > 0`
  have h4 : Integrable (fun t : ℝ => Real.exp (-hH.eigenvalues i * t ^ 2)) := by
    by_contra h
    exact h3 (integral_undef h)
  exact integrable_exp_neg_mul_sq_iff.mp h4
