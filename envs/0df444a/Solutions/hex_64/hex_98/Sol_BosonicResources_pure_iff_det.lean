-- Prove2me | solution 1 for BosonicResources.pure_iff_det
-- status  : ACCEPTED   (prove)
-- author  : @Senrui Chen
-- created : 2026-11-27T10:44:29.25966+00:00
-- url     : https://prove2.me/submissions/41ec9409-9104-4a76-b411-e61703f1ccb8

import Mathlib
import Definitions.hex_5b.hex_8f.Def_BosonicLearn_IsGaussianState
import Definitions.hex_bb.hex_51.Def_BosonicResources_IsPure
import Theorems.hex_e5.hex_de.Thm_BosonicResources_gaussian_overlap
open QAlgorithms.Papers.Independent.Dependency50.P33 (State IsDensity traceSize)
open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)
open BosonicLearn

open MeasureTheory ProbabilityTheory
open scoped ENNReal Matrix

open BosonicResources

open QAlgorithms.RealRegisters (Hilbert)
open QAlgorithms.Papers.Independent.Dependency50.P33 (rankOne)

noncomputable section

/-!
# A Gaussian state is pure iff `det Σ = 4⁻ⁿ`

Let `ρ = ρ(μ, Σ)` be an `n`-mode Gaussian state, with Fock-basis array `X = (ρ_{uv})`.

1. **Purity of a Gaussian state.** The overlap formula for Gaussian states (`gaussian_overlap`, with
   `ρ₁ = ρ₂ = ρ`) says that the iterated series `Tr ρ² = ∑_u ∑_v ρ_{uv} ρ_{vu}` converges and equals
   `det(Σ + Σ)^{-1/2} = (4ⁿ det Σ)^{-1/2}` (the exponential factor is `1` because `μ − μ = 0`). Hence
   `Tr ρ² = 1 ↔ det Σ = (1/4)ⁿ` (`det_criterion`).
2. **Pure ⇒ `Tr ρ² = 1`** (`purity_one_of_pure`). If `ρ_{uv} = ψ_u conj(ψ_v)` with `‖ψ‖ = 1`, then
   `ρ_{uv} ρ_{vu} = |ψ_u|² |ψ_v|²`, and `∑_u |ψ_u|² = ‖ψ‖² = 1` twice.
3. **`Tr ρ² = 1` ⇒ pure** (`pure_of_purity_one`), by elementary means (no spectral theorem). Write
   `d_u = ρ_{uu} ≥ 0`, so `∑_u d_u = 1`.
   * A density array is Hermitian and positive semidefinite on finitely supported vectors
     (`dens_herm`, `dens_posSemidef`). Positivity of the `2 × 2` principal minors gives `|ρ_{uv}|² ≤ d_u d_v`
     (`dens_minor`).
   * `ρ_{uv} ρ_{vu} = |ρ_{uv}|²`, so `∑_u ∑_v (d_u d_v − |ρ_{uv}|²) = 1 − Tr ρ² = 0`. A series of non-negative
     terms with sum zero vanishes termwise (applied to the outer and then to the inner series):
     `|ρ_{uv}|² = d_u d_v` for all `u, v` (`dens_minor_eq`).
   * Fix `u₀`. On the indices `(u₀, u, v)` the vector `w = (−ρ_{u₀u}, d_{u₀}, 0)` satisfies `⟨w, ρ w⟩ = 0`, by the
     previous step. A null vector of a positive semidefinite matrix lies in its kernel; the third component of
     `ρ w = 0` reads `ρ_{vu} d_{u₀} = ρ_{vu₀} ρ_{u₀u}` (`dens_rank_one`).
   * Choose `u₀` with `d_{u₀} > 0` (possible as `∑ d_u = 1`) and put `ψ_v = ρ_{vu₀} / √d_{u₀}`. Then
     `|ψ_v|² = d_v`, so `ψ ∈ ℓ²` with `‖ψ‖ = 1` (`exists_unit_vector`), and
     `ψ_v conj(ψ_u) = ρ_{vu₀} ρ_{u₀u} / d_{u₀} = ρ_{vu}`.
-/

/-! ### Density arrays: Hermiticity and positivity -/

/-- Diagonal entries of a density operator are real and non-negative. -/
private lemma dens_diag {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i : A) :
    (X i i).im = 0 ∧ 0 ≤ (X i i).re := by
  classical
  have h := hX.2.1 {i} (Pi.single i 1)
  simpa using h

/-- A density operator is Hermitian: the quadratic form on vectors supported on `{i, j}` is real; test it on
`e_i + e_j` and on `e_i + i e_j`. -/
private lemma dens_herm {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i j : A) :
    X j i = star (X i j) := by
  classical
  by_cases hij : i = j
  · subst hij
    exact (Complex.conj_eq_iff_im.mpr (dens_diag hX i).1).symm
  · have hji : j ≠ i := fun h => hij h.symm
    have hii := (dens_diag hX i).1
    have hjj := (dens_diag hX j).1
    have h1 := (hX.2.1 {i, j} (fun k => if k = i then 1 else if k = j then 1 else 0)).1
    have h2 := (hX.2.1 {i, j} (fun k => if k = i then 1 else if k = j then Complex.I else 0)).1
    simp [Finset.sum_pair hij, hji] at h1 h2
    apply Complex.ext
    · simp
      linarith
    · simp
      linarith

/-- A diagonal entry of a density array is the cast of its (real) real part. -/
private lemma dens_diag_eq {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (i : A) :
    X i i = (((X i i).re : ℝ) : ℂ) :=
  Complex.ext (by simp) (by simpa using (dens_diag hX i).1)

/-- `z · conj z = |z|²`. -/
private lemma cplx_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj']
  push_cast
  rfl

/-- For a density array, `X_{uv} X_{vu} = |X_{uv}|²`. -/
private lemma dens_mul_swap {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (u v : A) :
    X u v * X v u = ((‖X u v‖ ^ 2 : ℝ) : ℂ) := by
  rw [dens_herm hX u v, cplx_mul_star_self]

open scoped ComplexOrder in
/-- A density array is a positive semidefinite (infinite) matrix in Mathlib's sense: Hermitian, with a
non-negative quadratic form on finitely supported vectors. -/
private lemma dens_posSemidef {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) : X.PosSemidef := by
  refine ⟨?_, fun x => ?_⟩
  · ext i j
    rw [Matrix.conjTranspose_apply]
    exact (dens_herm hX j i).symm
  · have h := hX.2.1 x.support x
    show (0 : ℂ) ≤ ∑ i ∈ x.support, ∑ j ∈ x.support, star (x i) * X i j * x j
    rw [Complex.nonneg_iff]
    exact ⟨h.2, h.1.symm⟩

open scoped ComplexOrder in
/-- The `2 × 2` principal minors of a density array are non-negative: `|X_{uv}|² ≤ X_{uu} X_{vv}`. -/
private lemma dens_minor {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X) (u v : A) :
    ‖X u v‖ ^ 2 ≤ (X u u).re * (X v v).re := by
  have hM := (dens_posSemidef hX).submatrix ![u, v]
  have hdet := hM.det_nonneg
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at hdet
  rw [dens_mul_swap hX u v, dens_diag_eq hX u, dens_diag_eq hX v, ← Complex.ofReal_mul,
    ← Complex.ofReal_sub] at hdet
  have h := (Complex.nonneg_iff.mp hdet).1
  rw [Complex.ofReal_re] at h
  linarith

/-! ### Equality in all `2 × 2` minors when `Tr X² = 1` -/

/-- If `Tr X² = ∑_u ∑_v X_{uv} X_{vu} = 1` for a density array, then all `2 × 2` principal minors vanish:
`|X_{uv}|² = X_{uu} X_{vv}`. Indeed `∑_u ∑_v (X_{uu} X_{vv} − |X_{uv}|²) = 1 − 1 = 0` is a series of non-negative
terms. -/
private lemma dens_minor_eq {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X)
    (h1 : ∀ u, Summable (fun v => X u v * X v u))
    (h2 : Summable (fun u => ∑' v, X u v * X v u))
    (hP : ∑' u, ∑' v, X u v * X v u = 1) (u v : A) :
    ‖X u v‖ ^ 2 = (X u u).re * (X v v).re := by
  -- the diagonal sums to one
  have hd : HasSum (fun u => (X u u).re) 1 := by
    have h := hX.2.2.1.hasSum
    rwa [hX.2.2.2] at h
  -- the complex series `∑_u ∑_v X_{uv} X_{vu}` is the real series `∑_u ∑_v |X_{uv}|²`
  have hN1 : ∀ u, Summable (fun v => ‖X u v‖ ^ 2) := fun u => by
    have h := h1 u
    simp_rw [dens_mul_swap hX] at h
    exact Complex.summable_ofReal.mp h
  have hT : ∀ u, ∑' v, X u v * X v u = ((∑' v, ‖X u v‖ ^ 2 : ℝ) : ℂ) := fun u => by
    rw [Complex.ofReal_tsum]
    exact tsum_congr fun v => dens_mul_swap hX u v
  have hN2 : Summable (fun u => ∑' v, ‖X u v‖ ^ 2) := by
    have h := h2
    simp_rw [hT] at h
    exact Complex.summable_ofReal.mp h
  have hNP : ∑' u, ∑' v, ‖X u v‖ ^ 2 = 1 := by
    have h := hP
    simp_rw [hT] at h
    rw [← Complex.ofReal_tsum] at h
    exact_mod_cast h
  -- the `u`-th row of the defects `X_{uu} X_{vv} − |X_{uv}|² ≥ 0` sums to `X_{uu} − ∑_v |X_{uv}|² ≥ 0`
  have hrow : ∀ u, HasSum (fun v => (X u u).re * (X v v).re - ‖X u v‖ ^ 2)
      ((X u u).re - ∑' v, ‖X u v‖ ^ 2) := fun u => by
    have h := (hd.mul_left ((X u u).re)).sub (hN1 u).hasSum
    rwa [mul_one] at h
  have hrow0 : ∀ u, 0 ≤ (X u u).re - ∑' v, ‖X u v‖ ^ 2 := fun u =>
    (hrow u).nonneg fun v => sub_nonneg.mpr (dens_minor hX u v)
  -- the row sums add up to `1 − 1 = 0`, so every row sum vanishes
  have htot : HasSum (fun u => (X u u).re - ∑' v, ‖X u v‖ ^ 2) 0 := by
    have h := hd.sub hN2.hasSum
    rwa [hNP, sub_self] at h
  have hz : ∀ u, (X u u).re - ∑' v, ‖X u v‖ ^ 2 = 0 := fun u =>
    congrFun ((hasSum_zero_iff_of_nonneg hrow0).mp htot) u
  -- hence every defect vanishes
  have hrow' := hrow u
  rw [hz u] at hrow'
  have h := congrFun ((hasSum_zero_iff_of_nonneg
    (fun v => sub_nonneg.mpr (dens_minor hX u v))).mp hrow') v
  simp only [Pi.zero_apply] at h
  linarith

/-! ### Rank one -/

open scoped ComplexOrder in
/-- If all `2 × 2` principal minors of a density array vanish, the array has rank one: for every reference index
`u₀`, `X_{vu} X_{u₀u₀} = X_{vu₀} X_{u₀u}`. On the indices `(u₀, u, v)` the vector `w = (−X_{u₀u}, X_{u₀u₀}, 0)` is a
null vector of the positive semidefinite form, hence lies in the kernel of the `3 × 3` matrix; the claim is the
third component of `X w = 0`. (No distinctness of `u₀, u, v` is needed.) -/
private lemma dens_rank_one {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X)
    (heq : ∀ u v, ‖X u v‖ ^ 2 = (X u u).re * (X v v).re) (u₀ u v : A) :
    X v u * (((X u₀ u₀).re : ℝ) : ℂ) = X v u₀ * X u₀ u := by
  have hM := (dens_posSemidef hX).submatrix ![u₀, u, v]
  have e1 : X u₀ u₀ = (((X u₀ u₀).re : ℝ) : ℂ) := dens_diag_eq hX u₀
  have e2 : X u u = (((X u u).re : ℝ) : ℂ) := dens_diag_eq hX u
  have e4 : X u₀ u * X u u₀ = (((X u₀ u₀).re : ℝ) : ℂ) * (((X u u).re : ℝ) : ℂ) := by
    rw [dens_mul_swap hX u₀ u, heq u₀ u, Complex.ofReal_mul]
  -- the first two components of `X w`
  have r0 : X u₀ u₀ * (-(X u₀ u)) + X u₀ u * (((X u₀ u₀).re : ℝ) : ℂ) = 0 := by
    linear_combination (-(X u₀ u)) * e1
  have r1 : X u u₀ * (-(X u₀ u)) + X u u * (((X u₀ u₀).re : ℝ) : ℂ) = 0 := by
    linear_combination (((X u₀ u₀).re : ℝ) : ℂ) * e2 - e4
  -- `⟨w, X w⟩ = 0`, hence `X w = 0`
  have h0 : (X.submatrix ![u₀, u, v] ![u₀, u, v]) *ᵥ
      ![-(X u₀ u), (((X u₀ u₀).re : ℝ) : ℂ), 0] = 0 := by
    rw [← hM.dotProduct_mulVec_zero_iff]
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.submatrix_apply, Pi.star_apply]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_zero, add_zero, star_zero, zero_mul]
    rw [r0, r1]
    ring
  -- the third component
  have h2 := congrFun h0 2
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three, Matrix.submatrix_apply, Pi.zero_apply] at h2
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_zero, add_zero] at h2
  linear_combination h2

/-! ### Unit vectors of `ℓ²` -/

/-- `‖a‖² = ∑_u |a_u|²` in `ℓ²`. -/
private lemma lp_hasSum_norm_sq {I : Type} (a : Hilbert I) : HasSum (fun u => ‖a u‖ ^ 2) (‖a‖ ^ 2) := by
  have h := lp.hasSum_norm (p := (2 : ℝ≥0∞)) (by norm_num) a
  simpa using h

/-- A family of complex numbers whose squared moduli sum to `1` is a unit vector of `ℓ²`. -/
private lemma exists_unit_vector {I : Type} (f : I → ℂ) (hf : HasSum (fun v => ‖f v‖ ^ 2) 1) :
    ∃ ψ : Hilbert I, ‖ψ‖ = 1 ∧ ∀ v, ψ v = f v := by
  have hmem : Memℓp f 2 := by
    rw [memℓp_gen_iff (by norm_num)]
    simpa using hf.summable
  refine ⟨⟨f, hmem⟩, ?_, fun v => rfl⟩
  have h : HasSum (fun v => ‖f v‖ ^ 2) (‖(⟨f, hmem⟩ : Hilbert I)‖ ^ 2) :=
    lp_hasSum_norm_sq (⟨f, hmem⟩ : Hilbert I)
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp (h.unique hf)

/-! ### From `Tr X² = 1` to a unit vector -/

/-- A density array with `Tr X² = 1` is a rank-one projector `|ψ⟩⟨ψ|` with `‖ψ‖ = 1`. -/
private lemma pure_of_purity_one {A : Type} {X : Matrix A A ℂ} (hX : IsDensity X)
    (h1 : ∀ u, Summable (fun v => X u v * X v u))
    (h2 : Summable (fun u => ∑' v, X u v * X v u))
    (hP : ∑' u, ∑' v, X u v * X v u = 1) :
    ∃ ψ : Hilbert A, ‖ψ‖ = 1 ∧ X = rankOne ψ := by
  have heq := dens_minor_eq hX h1 h2 hP
  -- a reference index with non-zero population (the populations sum to `1`)
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, 0 < (X u₀ u₀).re := by
    by_contra hcon
    have hzero : ∀ u, (X u u).re = 0 := fun u =>
      le_antisymm (not_lt.mp fun h => hcon ⟨u, h⟩) (dens_diag hX u).2
    have h := hX.2.2.2
    simp [hzero] at h
  -- name the reference population `d₀`
  obtain ⟨d₀, hd₀⟩ : ∃ d₀ : ℝ, (X u₀ u₀).re = d₀ := ⟨_, rfl⟩
  rw [hd₀] at hu₀
  have heq0 : ∀ v, ‖X v u₀‖ ^ 2 = (X v v).re * d₀ := fun v => by rw [heq v u₀, hd₀]
  have hr : ∀ u v, X v u * ((d₀ : ℝ) : ℂ) = X v u₀ * X u₀ u := fun u v => by
    rw [← hd₀]
    exact dens_rank_one hX heq u₀ u v
  have hd₀C : ((d₀ : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu₀.ne'
  have hsqC2 : ((Real.sqrt d₀ : ℝ) : ℂ) * ((Real.sqrt d₀ : ℝ) : ℂ) = ((d₀ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hu₀.le]
  -- the vector `ψ_v = X_{v u₀} / √d₀` has `|ψ_v|² = X_{vv}`
  have hfn : ∀ v, ‖X v u₀ / ((Real.sqrt d₀ : ℝ) : ℂ)‖ ^ 2 = (X v v).re := fun v => by
    rw [norm_div, div_pow, heq0 v, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt hu₀.le,
      mul_div_assoc, div_self hu₀.ne', mul_one]
  have hsum : HasSum (fun v => ‖X v u₀ / ((Real.sqrt d₀ : ℝ) : ℂ)‖ ^ 2) 1 := by
    have h := hX.2.2.1.hasSum
    rw [hX.2.2.2] at h
    exact h.congr_fun hfn
  obtain ⟨ψ, hψ, hψf⟩ := exists_unit_vector (fun v => X v u₀ / ((Real.sqrt d₀ : ℝ) : ℂ)) hsum
  refine ⟨ψ, hψ, ?_⟩
  -- `ψ_v conj(ψ_u) = X_{v u₀} X_{u₀ u} / d₀ = X_{vu}`
  funext v u
  show X v u = ψ v * star (ψ u)
  have hh : star (X u u₀) = X u₀ u := (dens_herm hX u u₀).symm
  rw [hψf, hψf, star_div₀, hh, Complex.star_def, Complex.conj_ofReal, div_mul_div_comm, hsqC2,
    ← hr u v, mul_div_assoc, div_self hd₀C, mul_one]

/-! ### From a unit vector to `Tr X² = 1` -/

/-- For a rank-one projector `X = |ψ⟩⟨ψ|` with `‖ψ‖ = 1`, `Tr X² = ∑_u ∑_v X_{uv} X_{vu} = 1`. -/
private lemma purity_one_of_pure {A : Type} {X : Matrix A A ℂ} (ψ : Hilbert A) (hψ : ‖ψ‖ = 1)
    (hX : X = rankOne ψ) : ∑' u, ∑' v, X u v * X v u = 1 := by
  have hs : HasSum (fun u => ‖ψ u‖ ^ 2) 1 := by
    have h := lp_hasSum_norm_sq ψ
    rwa [hψ, one_pow] at h
  have hterm : ∀ u v, X u v * X v u = ((‖ψ u‖ ^ 2 * ‖ψ v‖ ^ 2 : ℝ) : ℂ) := fun u v => by
    rw [hX]
    show ψ u * star (ψ v) * (ψ v * star (ψ u)) = _
    rw [Complex.ofReal_mul, ← cplx_mul_star_self, ← cplx_mul_star_self]
    ring
  have hrow : ∀ u, ∑' v, X u v * X v u = ((‖ψ u‖ ^ 2 : ℝ) : ℂ) := fun u => by
    simp_rw [hterm]
    rw [← Complex.ofReal_tsum, (hs.mul_left (‖ψ u‖ ^ 2)).tsum_eq, mul_one]
  simp_rw [hrow]
  rw [← Complex.ofReal_tsum, hs.tsum_eq, Complex.ofReal_one]

/-! ### The determinant criterion -/

/-- `(4ⁿ D)^{-1/2} = 1` iff `D = (1/4)ⁿ`. -/
private lemma det_criterion (n : ℕ) (D : ℝ) :
    1 / Real.sqrt ((2 : ℝ) ^ (n + n) * D) = 1 ↔ D = (1 / 4 : ℝ) ^ n := by
  have h4 : (2 : ℝ) ^ (n + n) = 4 ^ n := by
    rw [← two_mul, pow_mul]
    norm_num
  have h4pos : (0 : ℝ) < 4 ^ n := by positivity
  rw [h4, one_div, inv_eq_one, Real.sqrt_eq_one, one_div, inv_pow]
  constructor
  · intro h
    field_simp
    linarith
  · intro h
    rw [h]
    field_simp

/-- **A Gaussian state is pure if and only if `det Σ = 4^{-n}`.** -/
theorem solution {n : ℕ} (ρ : State (Occupation (Fin n))) (μ : Fin n ⊕ Fin n → ℝ)
    (S : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) ℝ) (hρ : IsGaussianState ρ μ S) :
    IsPure ρ ↔ S.det = (1 / 4 : ℝ) ^ n := by
  -- `Tr ρ² = det(Σ + Σ)^{-1/2}`, as a convergent iterated series
  obtain ⟨-, -, h1, h2, hP⟩ := gaussian_overlap ρ ρ μ μ S S hρ hρ
  have hdet : (S + S).det = (2 : ℝ) ^ (n + n) * S.det := by
    rw [← two_smul ℝ S, Matrix.det_smul, Fintype.card_sum, Fintype.card_fin]
  rw [sub_self, zero_dotProduct, mul_zero, Real.exp_zero, mul_one, hdet] at hP
  rw [← det_criterion n S.det]
  constructor
  · -- pure ⇒ `Tr ρ² = 1`
    rintro ⟨ψ, hψ, hX⟩
    have h := purity_one_of_pure ψ hψ hX
    rw [hP] at h
    exact_mod_cast h
  · -- `Tr ρ² = 1` ⇒ pure
    intro h
    rw [h, Complex.ofReal_one] at hP
    exact pure_of_purity_one ρ.density h1 h2 hP

end
