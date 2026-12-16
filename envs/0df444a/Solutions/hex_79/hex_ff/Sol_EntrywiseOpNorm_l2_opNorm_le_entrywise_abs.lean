-- Prove2me | solution 1 for EntrywiseOpNorm.l2_opNorm_le_entrywise_abs
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T07:18:38.766656+00:00
-- url     : https://prove2.me/submissions/5a70330c-21d6-41ea-a2bd-d22c2720ac56

import Mathlib

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder
open scoped Matrix.Norms.L2Operator

noncomputable section

namespace OpNormTK

variable {n : Type} [Fintype n] [DecidableEq n]

/-- Mirrored C*-identity. -/
theorem l2_opNorm_mul_conjTranspose_self (A : Matrix n n ℂ) : ‖A * Aᴴ‖ = ‖A‖ * ‖A‖ := by
  have h := Matrix.l2_opNorm_conjTranspose_mul_self Aᴴ
  rwa [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h

/-- Each eigenvalue of a positive semidefinite matrix is at most its trace. -/
theorem eig_le_trace (A : Matrix n n ℂ) (h : A.PosSemidef) (i : n) :
    h.1.eigenvalues i ≤ A.trace.re := by
  rw [h.1.trace_eq_sum_eigenvalues]
  simp only [Complex.re_sum]
  exact Finset.single_le_sum (fun j _ => h.eigenvalues_nonneg j) (Finset.mem_univ i)


/-- Entrywise modulus of a matrix, kept complex-valued. -/
def absM (G : Matrix n n ℂ) : Matrix n n ℂ := Matrix.of fun i j => ((‖G i j‖ : ℝ) : ℂ)

/-- Entrywise modulus of a vector. -/
def absV (x : n → ℂ) : n → ℂ := fun i => ((‖x i‖ : ℝ) : ℂ)

theorem absV_norm (x : n → ℂ) (i : n) : ‖absV x i‖ = ‖x i‖ := by
  simp [absV, Complex.norm_real]

/-- The L2 norm is monotone under entrywise domination of moduli. -/
theorem l2_norm_mono (a b : n → ℂ) (h : ∀ i, ‖a i‖ ≤ ‖b i‖) :
    ‖(WithLp.toLp 2 a : EuclideanSpace ℂ n)‖ ≤ ‖(WithLp.toLp 2 b : EuclideanSpace ℂ n)‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum (fun i _ => ?_))
  simpa using pow_le_pow_left₀ (norm_nonneg (a i)) (h i) 2

/-- Componentwise triangle inequality for `mulVec`. -/
theorem mulVec_dom_le (K L : Matrix n n ℂ) (h : ∀ i j, ‖K i j‖ ≤ ‖L i j‖)
    (x : n → ℂ) (i : n) : ‖(K *ᵥ x) i‖ ≤ ‖(absM L *ᵥ absV x) i‖ := by
  have hR : (absM L *ᵥ absV x) i = ((∑ j, ‖L i j‖ * ‖x j‖ : ℝ) : ℂ) := by
    simp only [Matrix.mulVec, dotProduct, absM, absV, Matrix.of_apply,
      Complex.ofReal_sum, Complex.ofReal_mul]
  rw [hR, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Finset.sum_nonneg (fun j _ => by positivity))]
  calc ‖(K *ᵥ x) i‖ = ‖∑ j, K i j * x j‖ := by rw [Matrix.mulVec, dotProduct]
    _ ≤ ∑ j, ‖K i j * x j‖ := norm_sum_le _ _
    _ = ∑ j, ‖K i j‖ * ‖x j‖ := by simp [norm_mul]
    _ ≤ ∑ j, ‖L i j‖ * ‖x j‖ := Finset.sum_le_sum (fun j _ =>
        mul_le_mul_of_nonneg_right (h i j) (norm_nonneg _))

theorem norm_absV (x : n → ℂ) :
    ‖(WithLp.toLp 2 (absV x) : EuclideanSpace ℂ n)‖ = ‖(WithLp.toLp 2 x : EuclideanSpace ℂ n)‖ :=
  le_antisymm (l2_norm_mono _ _ (fun i => le_of_eq (absV_norm x i)))
    (l2_norm_mono _ _ (fun i => le_of_eq (absV_norm x i).symm))

/-- **Master bound:** if `K` is entrywise dominated in modulus by `L`, then the operator
norm of `K` is at most that of the entrywise modulus of `L`. -/
theorem l2_opNorm_le_absM_of_dom (K L : Matrix n n ℂ) (h : ∀ i j, ‖K i j‖ ≤ ‖L i j‖) :
    ‖K‖ ≤ ‖absM L‖ := by
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) (fun x => ?_)
  have hev : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) K) x
      = (WithLp.toLp 2 (K *ᵥ (WithLp.ofLp x)) : EuclideanSpace ℂ n) := rfl
  have hx : (WithLp.toLp 2 (WithLp.ofLp x) : EuclideanSpace ℂ n) = x := rfl
  have hmv := Matrix.l2_opNorm_mulVec (absM L)
    (WithLp.toLp 2 (absV (WithLp.ofLp x)) : EuclideanSpace ℂ n)
  rw [hev]
  calc ‖(WithLp.toLp 2 (K *ᵥ (WithLp.ofLp x)) : EuclideanSpace ℂ n)‖
      ≤ ‖(WithLp.toLp 2 (absM L *ᵥ absV (WithLp.ofLp x)) : EuclideanSpace ℂ n)‖ :=
        l2_norm_mono _ _ (fun i => mulVec_dom_le K L h (WithLp.ofLp x) i)
    _ ≤ ‖absM L‖ * ‖(WithLp.toLp 2 (absV (WithLp.ofLp x)) : EuclideanSpace ℂ n)‖ := hmv
    _ = ‖absM L‖ * ‖x‖ := by rw [norm_absV, hx]

/-- **(F5)** The entrywise modulus dominates the operator norm. -/
theorem l2_opNorm_absM_le (G : Matrix n n ℂ) : ‖G‖ ≤ ‖absM G‖ :=
  l2_opNorm_le_absM_of_dom G G (fun _ _ => le_refl _)

/-- **(F6)** Entrywise monotonicity, when the dominating matrix already has
nonnegative real entries. -/
theorem l2_opNorm_mono_of_dom (K L : Matrix n n ℂ) (h : ∀ i j, ‖K i j‖ ≤ ‖L i j‖)
    (hL : absM L = L) : ‖K‖ ≤ ‖L‖ := by
  have hb := l2_opNorm_le_absM_of_dom K L h
  rwa [hL] at hb

theorem norm_sq_eq_sum (v : n → ℂ) :
    ‖(WithLp.toLp 2 v : EuclideanSpace ℂ n)‖ ^ 2 = ∑ i, ‖v i‖ ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => by positivity))]

/-- The quadratic form of a matrix is controlled by its operator norm. -/
theorem quadForm_le (X : Matrix n n ℂ) (v : n → ℂ) :
    (star v ⬝ᵥ (X *ᵥ v)).re ≤ ‖X‖ * ∑ i, ‖v i‖ ^ 2 := by
  classical
  set vL : EuclideanSpace ℂ n := WithLp.toLp 2 v with hvL
  have hinner : (inner ℂ vL (WithLp.toLp 2 (X *ᵥ v)) : ℂ) = star v ⬝ᵥ (X *ᵥ v) :=
    dotProduct_comm _ _
  have hcs : ‖(inner ℂ vL (WithLp.toLp 2 (X *ᵥ v)) : ℂ)‖
      ≤ ‖vL‖ * ‖(WithLp.toLp 2 (X *ᵥ v) : EuclideanSpace ℂ n)‖ := norm_inner_le_norm _ _
  have hmv := Matrix.l2_opNorm_mulVec X vL
  have hstep : ‖(inner ℂ vL (WithLp.toLp 2 (X *ᵥ v)) : ℂ)‖ ≤ ‖X‖ * ‖vL‖ ^ 2 := by
    refine le_trans hcs ?_
    have : ‖(WithLp.toLp 2 (X *ᵥ v) : EuclideanSpace ℂ n)‖ ≤ ‖X‖ * ‖vL‖ := by
      simpa [hvL] using hmv
    nlinarith [norm_nonneg vL, norm_nonneg X, this]
  calc (star v ⬝ᵥ (X *ᵥ v)).re ≤ ‖star v ⬝ᵥ (X *ᵥ v)‖ := Complex.re_le_norm _
    _ = ‖(inner ℂ vL (WithLp.toLp 2 (X *ᵥ v)) : ℂ)‖ := by rw [hinner]
    _ ≤ ‖X‖ * ‖vL‖ ^ 2 := hstep
    _ = ‖X‖ * ∑ i, ‖v i‖ ^ 2 := by rw [norm_sq_eq_sum]

/-- **(F3)** For positive semidefinite `F`, the trace pairing is controlled by the
operator norm: `tr(F X) ≤ ‖X‖ · tr F`. -/
theorem trace_mul_le (F X : Matrix n n ℂ) (hF : F.PosSemidef) :
    (F * X).trace.re ≤ ‖X‖ * F.trace.re := by
  classical
  set S := CFC.sqrt F with hSd
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)
  have hsq : S * Sᴴ = F := by
    rw [hS.isHermitian.eq, hSd, CFC.sqrt_mul_sqrt_self F hF.nonneg]
  set v : n → (n → ℂ) := fun k i => S i k with hv
  -- F is the sum of the rank-one projectors onto the columns of its square root
  have hFsum : F = ∑ k, (Matrix.of fun p q => v k p * conj (v k q) : Matrix n n ℂ) := by
    ext p q
    rw [Matrix.sum_apply]
    conv_lhs => rw [← hsq]
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => by
      rw [Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.star_def])
  -- each rank-one term pairs against X as a quadratic form
  have hCk : ∀ k, ((Matrix.of fun p q => v k p * conj (v k q) : Matrix n n ℂ) * X).trace
      = star (v k) ⬝ᵥ (X *ᵥ (v k)) := by
    intro k
    have hlhs : ((Matrix.of fun p q => v k p * conj (v k q) : Matrix n n ℂ) * X).trace
        = ∑ q, ∑ p, conj (v k q) * X q p * v k p := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun p _ => by ring))
    have hrhs : star (v k) ⬝ᵥ (X *ᵥ (v k)) = ∑ q, ∑ p, conj (v k q) * X q p * v k p := by
      rw [dotProduct]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => by
        simp only [Pi.star_apply, RCLike.star_def]; ring)
    rw [hlhs, hrhs]
  -- the trace of F is the total column weight
  have htr : F.trace.re = ∑ k, ∑ i, ‖v k i‖ ^ 2 := by
    conv_lhs => rw [hFsum]
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.of_apply, Complex.re_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [Complex.mul_conj']
    simp [← Complex.ofReal_pow]
  -- assemble
  have hLtr : (F * X).trace = ∑ k, star (v k) ⬝ᵥ (X *ᵥ (v k)) := by
    conv_lhs => rw [hFsum]
    rw [Matrix.sum_mul, Matrix.trace_sum]
    exact Finset.sum_congr rfl (fun k _ => hCk k)
  rw [hLtr, Complex.re_sum, htr, Finset.mul_sum]
  exact Finset.sum_le_sum (fun k _ => quadForm_le X (v k))

end OpNormTK

-- ===== the target theorem, at top level =====

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder
open scoped Matrix.Norms.L2Operator

theorem solution {n : Type} [Fintype n] [DecidableEq n] (G : Matrix n n ℂ) :
    ‖G‖ ≤ ‖(Matrix.of fun i j => ((‖G i j‖ : ℝ) : ℂ) : Matrix n n ℂ)‖ :=
  OpNormTK.l2_opNorm_absM_le G

end
