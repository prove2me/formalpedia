-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P57.instantaneous_measurement_impossible
-- status  : ACCEPTED   (prove)
-- author  : @Brian Carpenter
-- created : 2026-12-16T18:00:06.249632+00:00
-- url     : https://prove2.me/submissions/63b0ff2f-aea5-410f-91d0-27311fd290b6

import Definitions.hex_7b.hex_34.Def_QAlgorithms_Papers_Independent_Intake100_P57
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual

set_option autoImplicit false
set_option maxHeartbeats 1000000

open scoped Matrix ComplexConjugate ComplexOrder MatrixOrder Kronecker
open scoped Matrix.Norms.L2Operator
open scoped InnerProductSpace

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

/-- **(F8)** A rank-one matrix `v v†` has operator norm at most `‖v‖²`.
Only the `≤` direction is needed: both uses in Theorem IV.1 are upper bounds. -/
theorem l2_opNorm_rankOne_le (v : n → ℂ) :
    ‖(Matrix.of fun i j => v i * conj (v j) : Matrix n n ℂ)‖ ≤ ∑ i, ‖v i‖ ^ 2 := by
  classical
  -- v v† = W * Wᴴ for the column matrix W
  set W : Matrix n Unit ℂ := Matrix.of fun i _ => v i with hW
  have hfac : (Matrix.of fun i j => v i * conj (v j) : Matrix n n ℂ) = W * Wᴴ := by
    ext i j
    rw [Matrix.mul_apply]
    simp [hW, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [hfac]
  have hcs : ‖W * Wᴴ‖ = ‖W‖ * ‖W‖ := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self Wᴴ
    rwa [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose] at h
  rw [hcs]
  -- ‖W‖ ^ 2 = ∑ ‖v i‖ ^ 2 : bound the column matrix norm by the vector norm
  have hWb : ‖W‖ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) := by
    rw [Matrix.l2_opNorm_def]
    refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) (fun x => ?_)
    have hev : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) W) x
        = (WithLp.toLp 2 (W *ᵥ (WithLp.ofLp x)) : EuclideanSpace ℂ n) := rfl
    rw [hev, EuclideanSpace.norm_eq]
    have hone : ∀ i, (W *ᵥ (WithLp.ofLp x)) i = v i * (WithLp.ofLp x) () := by
      intro i; simp [hW, Matrix.mulVec, dotProduct]
    have hx : ‖x‖ = ‖(WithLp.ofLp x) ()‖ := by
      rw [EuclideanSpace.norm_eq, Fintype.sum_unique, Real.sqrt_sq (norm_nonneg _)]
    calc Real.sqrt (∑ i, ‖(WithLp.toLp 2 (W *ᵥ (WithLp.ofLp x)) : EuclideanSpace ℂ n) i‖ ^ 2)
        = Real.sqrt (∑ i, ‖v i‖ ^ 2 * ‖(WithLp.ofLp x) ()‖ ^ 2) := by
          congr 1
          exact Finset.sum_congr rfl (fun i _ => by rw [show
            (WithLp.toLp 2 (W *ᵥ (WithLp.ofLp x)) : EuclideanSpace ℂ n) i
              = v i * (WithLp.ofLp x) () from hone i, norm_mul, mul_pow])
      _ = Real.sqrt (∑ i, ‖v i‖ ^ 2) * ‖(WithLp.ofLp x) ()‖ := by
          rw [← Finset.sum_mul, Real.sqrt_mul (Finset.sum_nonneg (fun i _ => by positivity)),
            Real.sqrt_sq (norm_nonneg _)]
      _ = Real.sqrt (∑ i, ‖v i‖ ^ 2) * ‖x‖ := by rw [hx]
      _ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * ‖x‖ := le_refl _
  have hnn : (0:ℝ) ≤ ∑ i, ‖v i‖ ^ 2 := Finset.sum_nonneg (fun i _ => by positivity)
  calc ‖W‖ * ‖W‖ ≤ Real.sqrt (∑ i, ‖v i‖ ^ 2) * Real.sqrt (∑ i, ‖v i‖ ^ 2) :=
        mul_le_mul hWb hWb (norm_nonneg _) (Real.sqrt_nonneg _)
    _ = ∑ i, ‖v i‖ ^ 2 := Real.mul_self_sqrt hnn

variable {a : Type} {m : Type} [Fintype a] [DecidableEq a] [Fintype m] [DecidableEq m]

/-- **(F4), upper bound form.** A matrix block diagonal over the first index, with blocks
`B k`, has operator norm at most the largest block norm. -/
theorem l2_opNorm_blockDiag_le (B : a → Matrix m m ℂ) (C : ℝ) (hC : 0 ≤ C)
    (hB : ∀ k, ‖B k‖ ≤ C) :
    ‖(Matrix.of fun p q : a × m => if p.1 = q.1 then B p.1 p.2 q.2 else 0)‖ ≤ C := by
  classical
  set M : Matrix (a × m) (a × m) ℂ :=
    Matrix.of fun p q => if p.1 = q.1 then B p.1 p.2 q.2 else 0 with hM
  rw [Matrix.l2_opNorm_def]
  refine ContinuousLinearMap.opNorm_le_bound _ hC (fun x => ?_)
  set y : (a × m) → ℂ := WithLp.ofLp x with hy
  have hev : ((Matrix.toEuclideanLin ≪≫ₗ LinearMap.toContinuousLinearMap) M) x
      = (WithLp.toLp 2 (M *ᵥ y) : EuclideanSpace ℂ (a × m)) := rfl
  -- the matrix acts blockwise
  have hact : ∀ k i, (M *ᵥ y) (k, i) = (B k *ᵥ (fun j => y (k, j))) i := by
    intro k i
    simp only [Matrix.mulVec, dotProduct, hM, Matrix.of_apply]
    rw [Fintype.sum_prod_type]
    refine (Finset.sum_eq_single k (fun l _ hl => ?_) (fun hk => absurd (Finset.mem_univ k) hk)).trans ?_
    · refine Finset.sum_eq_zero (fun j _ => ?_)
      rw [if_neg (Ne.symm hl), zero_mul]
    · exact Finset.sum_congr rfl (fun j _ => by rw [if_pos rfl])
  -- blockwise norm bound
  have hblk : ∀ k, (∑ i, ‖(M *ᵥ y) (k, i)‖ ^ 2) ≤ C ^ 2 * ∑ i, ‖y (k, i)‖ ^ 2 := by
    intro k
    have h1 : (∑ i, ‖(M *ᵥ y) (k, i)‖ ^ 2)
        = ‖(WithLp.toLp 2 (B k *ᵥ (fun j => y (k, j))) : EuclideanSpace ℂ m)‖ ^ 2 := by
      rw [norm_sq_eq_sum]
      exact Finset.sum_congr rfl (fun i _ => by rw [hact k i])
    have h2 : ‖(WithLp.toLp 2 (B k *ᵥ (fun j => y (k, j))) : EuclideanSpace ℂ m)‖
        ≤ ‖B k‖ * ‖(WithLp.toLp 2 (fun j => y (k, j)) : EuclideanSpace ℂ m)‖ := by
      simpa using Matrix.l2_opNorm_mulVec (B k)
        (WithLp.toLp 2 (fun j => y (k, j)) : EuclideanSpace ℂ m)
    have h3 : ‖B k‖ * ‖(WithLp.toLp 2 (fun j => y (k, j)) : EuclideanSpace ℂ m)‖
        ≤ C * ‖(WithLp.toLp 2 (fun j => y (k, j)) : EuclideanSpace ℂ m)‖ :=
      mul_le_mul_of_nonneg_right (hB k) (norm_nonneg _)
    rw [h1]
    calc ‖(WithLp.toLp 2 (B k *ᵥ (fun j => y (k, j))) : EuclideanSpace ℂ m)‖ ^ 2
        ≤ (C * ‖(WithLp.toLp 2 (fun j => y (k, j)) : EuclideanSpace ℂ m)‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (le_trans h2 h3) 2
      _ = C ^ 2 * ∑ i, ‖y (k, i)‖ ^ 2 := by
          rw [mul_pow, norm_sq_eq_sum]
  -- assemble
  rw [hev, EuclideanSpace.norm_eq]
  have hsum : (∑ p : a × m, ‖(WithLp.toLp 2 (M *ᵥ y) : EuclideanSpace ℂ (a × m)) p‖ ^ 2)
      ≤ C ^ 2 * ∑ p : a × m, ‖y p‖ ^ 2 := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Finset.mul_sum]
    exact Finset.sum_le_sum (fun k _ => hblk k)
  have hxn : ‖x‖ = Real.sqrt (∑ p : a × m, ‖y p‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
  rw [hxn, ← Real.sqrt_mul_self hC, ← Real.sqrt_mul (by positivity)]
  refine Real.sqrt_le_sqrt (le_trans hsum (le_of_eq ?_))
  rw [← Real.sqrt_mul_self hC]
  ring

/-- The trace of a product of two positive semidefinite matrices is nonnegative. -/
theorem trace_mul_nonneg (F B : Matrix n n ℂ) (hF : F.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (F * B).trace.re := by
  classical
  set S := CFC.sqrt F with hSd
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)
  have hsq : S * Sᴴ = F := by
    rw [hS.isHermitian.eq, hSd, CFC.sqrt_mul_sqrt_self F hF.nonneg]
  set v : n → (n → ℂ) := fun k i => S i k with hv
  have hFsum : F = ∑ k, (Matrix.of fun p q => v k p * conj (v k q) : Matrix n n ℂ) := by
    ext p q
    rw [Matrix.sum_apply]
    conv_lhs => rw [← hsq]
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun k _ => by
      rw [Matrix.of_apply, Matrix.conjTranspose_apply, RCLike.star_def])
  have hCk : ∀ k, ((Matrix.of fun p q => v k p * conj (v k q) : Matrix n n ℂ) * B).trace
      = star (v k) ⬝ᵥ (B *ᵥ (v k)) := by
    intro k
    have hlhs : ((Matrix.of fun p q => v k p * conj (v k q) : Matrix n n ℂ) * B).trace
        = ∑ q, ∑ p, conj (v k q) * B q p * v k p := by
      rw [Matrix.trace]
      simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl (fun q _ => Finset.sum_congr rfl (fun p _ => by ring))
    have hrhs : star (v k) ⬝ᵥ (B *ᵥ (v k)) = ∑ q, ∑ p, conj (v k q) * B q p * v k p := by
      rw [dotProduct]
      refine Finset.sum_congr rfl (fun q _ => ?_)
      rw [Matrix.mulVec, dotProduct, Finset.mul_sum]
      exact Finset.sum_congr rfl (fun p _ => by
        simp only [Pi.star_apply, RCLike.star_def]; ring)
    rw [hlhs, hrhs]
  have hLtr : (F * B).trace = ∑ k, star (v k) ⬝ᵥ (B *ᵥ (v k)) := by
    conv_lhs => rw [hFsum]
    rw [Matrix.sum_mul, Matrix.trace_sum]
    exact Finset.sum_congr rfl (fun k _ => hCk k)
  rw [hLtr, Complex.re_sum]
  refine Finset.sum_nonneg (fun k _ => ?_)
  have hq := hB.dotProduct_mulVec_nonneg (v k)
  exact (Complex.le_def.mp hq).1

/-- **Step 3.** A positive semidefinite matrix is dominated by its trace times the identity. -/
theorem le_trace_smul_one (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    A ≤ algebraMap ℝ (Matrix n n ℂ) A.trace.re := by
  refine le_algebraMap_of_spectrum_le (R := ℝ) (fun x hx => ?_) ?_
  · rw [hA.1.spectrum_real_eq_range_eigenvalues] at hx
    obtain ⟨i, rfl⟩ := hx
    exact eig_le_trace A hA i
  · exact Matrix.isHermitian_iff_isSelfAdjoint.mp hA.1

/-- The same, as positive semidefiniteness of the difference. -/
theorem trace_smul_one_sub_psd (A : Matrix n n ℂ) (hA : A.PosSemidef) :
    (((A.trace.re : ℝ) : ℂ) • (1 : Matrix n n ℂ) - A).PosSemidef := by
  have h := le_trace_smul_one A hA
  have halg : algebraMap ℝ (Matrix n n ℂ) A.trace.re
      = ((A.trace.re : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]
    simp
  rw [halg] at h
  exact Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)

/-- Operator monotonicity of the trace pairing against a positive semidefinite weight. -/
theorem trace_mul_mono (F N1 N2 : Matrix n n ℂ) (hF : F.PosSemidef) (h : N1 ≤ N2) :
    (F * N1).trace.re ≤ (F * N2).trace.re := by
  have hd : (N2 - N1).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have hnn := trace_mul_nonneg F (N2 - N1) hF hd
  rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re] at hnn
  linarith

/-- The partial trace is the sum of the diagonal blocks. -/
theorem traceRight_eq_sum_blocks {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (M : Matrix (A × B) (A × B) ℂ) :
    QAlgorithms.traceRight M = ∑ u : B, M.submatrix (fun y => (y, u)) (fun z => (z, u)) := by
  ext y z
  simp [QAlgorithms.traceRight, Matrix.sum_apply]

/-- **Partial-trace positivity**, as a three-line consequence of block positivity. -/
theorem traceRight_posSemidef {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (M : Matrix (A × B) (A × B) ℂ) (hM : M.PosSemidef) :
    (QAlgorithms.traceRight M).PosSemidef := by
  rw [traceRight_eq_sum_blocks]
  refine Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg (fun u _ => ?_))
  exact Matrix.nonneg_iff_posSemidef.mpr (hM.submatrix _)

/-- The partial trace preserves the full trace. -/
theorem traceRight_trace {A B : Type} [Fintype A] [Fintype B] (M : Matrix (A × B) (A × B) ℂ) : (QAlgorithms.traceRight M).trace = M.trace := by
  rw [Matrix.trace, Matrix.trace, Fintype.sum_prod_type]
  exact Finset.sum_congr rfl (fun y _ => by simp [QAlgorithms.traceRight, Matrix.diag_apply])

/-- The partial trace is additive. -/
theorem traceRight_sum {A B : Type} [Fintype A] [Fintype B] {ι : Type} [Fintype ι]
    (M : ι → Matrix (A × B) (A × B) ℂ) :
    QAlgorithms.traceRight (∑ i, M i) = ∑ i, QAlgorithms.traceRight (M i) := by
  ext y z
  simp only [QAlgorithms.traceRight, Matrix.of_apply, Matrix.sum_apply, Finset.sum_comm (γ := B)]

theorem kronecker_sub_right {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (P : Matrix A A ℂ) (T1 T2 : Matrix B B ℂ) :
    P ⊗ₖ (T2 - T1) = P ⊗ₖ T2 - P ⊗ₖ T1 := by
  ext p q
  simp [Matrix.kronecker_apply, mul_sub]

/-- Kronecker product is monotone in its right factor against a PSD left factor. -/
theorem kronecker_mono_right {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (P : Matrix A A ℂ) (T1 T2 : Matrix B B ℂ)
    (hP : P.PosSemidef) (h : T1 ≤ T2) : P ⊗ₖ T1 ≤ P ⊗ₖ T2 := by
  have hd : (T2 - T1).PosSemidef := Matrix.nonneg_iff_posSemidef.mp (sub_nonneg.mpr h)
  have hk := hP.kronecker hd
  rw [kronecker_sub_right] at hk
  exact sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr hk)

/-- Pairing against `P ⊗ 1` only sees the partial trace. -/
theorem trace_mul_kronecker_one {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] (Bm : Matrix (A × B) (A × B) ℂ) (P : Matrix A A ℂ) :
    (Bm * (P ⊗ₖ (1 : Matrix B B ℂ))).trace = (QAlgorithms.traceRight Bm * P).trace := by
  classical
  have key : ∀ y : A, (∑ u : B, ∑ z : A, ∑ v : B,
        Bm (y, u) (z, v) * (P z y * (if v = u then (1 : ℂ) else 0)))
      = ∑ z : A, (∑ u : B, Bm (y, u) (z, u)) * P z y := by
    intro y
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [Finset.sum_eq_single u (fun v _ hv => by simp [if_neg hv])
      (fun hk => absurd (Finset.mem_univ u) hk)]
    simp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, QAlgorithms.traceRight, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.kronecker_apply, Matrix.one_apply]
  exact Finset.sum_congr rfl (fun y _ => key y)

theorem kronecker_smul_right {A B : Type} [Fintype A] [Fintype B] (P : Matrix A A ℂ)
    (c : ℂ) (T : Matrix B B ℂ) : P ⊗ₖ (c • T) = c • (P ⊗ₖ T) := by
  ext p q
  simp [Matrix.kronecker_apply, mul_comm, mul_left_comm]

/-- **Steps 3 and 4 combined.** Pairing a positive semidefinite weight against `P ⊗ T`
costs at most `tr T` times the pairing against the partial trace. -/
theorem trace_mul_kronecker_le {A B : Type} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Bm : Matrix (A × B) (A × B) ℂ) (P : Matrix A A ℂ) (T : Matrix B B ℂ)
    (hBm : Bm.PosSemidef) (hP : P.PosSemidef) (hT : T.PosSemidef) :
    (Bm * (P ⊗ₖ T)).trace.re ≤ T.trace.re * (QAlgorithms.traceRight Bm * P).trace.re := by
  have hTle : T ≤ ((T.trace.re : ℝ) : ℂ) • (1 : Matrix B B ℂ) :=
    sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr (trace_smul_one_sub_psd T hT))
  have hmono := trace_mul_mono Bm (P ⊗ₖ T) (P ⊗ₖ (((T.trace.re : ℝ) : ℂ) • (1 : Matrix B B ℂ)))
    hBm (kronecker_mono_right P T _ hP hTle)
  refine le_trans hmono (le_of_eq ?_)
  rw [kronecker_smul_right, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    Complex.re_ofReal_mul, trace_mul_kronecker_one]

/-- The trace of a product of two positive semidefinite matrices is a nonnegative real.
Stronger than the `.re` version: this gives `0 ≤ z` in `ℂ`, so the trace is real too. -/
theorem trace_mul_nonneg_C (F Bm : Matrix n n ℂ) (hF : F.PosSemidef) (hB : Bm.PosSemidef) :
    0 ≤ (F * Bm).trace := by
  classical
  set S := CFC.sqrt F with hSd
  have hS : S.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)
  have hsq : S * S = F := by rw [hSd, CFC.sqrt_mul_sqrt_self F hF.nonneg]
  have htr : (F * Bm).trace = (S * Bm * S).trace := by
    conv_lhs => rw [← hsq]
    rw [mul_assoc, Matrix.trace_mul_comm]
  rw [htr]
  have hP : (S * Bm * Sᴴ).PosSemidef := hB.mul_mul_conjTranspose_same S
  rw [hS.isHermitian.eq] at hP
  exact hP.trace_nonneg

/-! ### Step 5 support: quadratic forms and almost-orthogonal families -/

/-- A nonnegative real multiple of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_real_smul (c : ℝ) (hc : 0 ≤ c) (P : Matrix n n ℂ) (hP : P.PosSemidef) :
    (((c : ℝ) : ℂ) • P).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hP.1.eq]
    simp [RCLike.star_def]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr hc) (hP.dotProduct_mulVec_nonneg x)

/-- **Operator norm from the quadratic form.** -/
theorem l2_opNorm_le_of_quadForm (M : Matrix n n ℂ) (hM : M.PosSemidef) (C : ℝ) (hC : 0 ≤ C)
    (h : ∀ x : n → ℂ, (star x ⬝ᵥ (M *ᵥ x)).re ≤ C * ∑ i, ‖x i‖ ^ 2) :
    ‖M‖ ≤ C := by
  classical
  have halg : algebraMap ℝ (Matrix n n ℂ) C = ((C : ℝ) : ℂ) • (1 : Matrix n n ℂ) := by
    rw [Algebra.algebraMap_eq_smul_one]; simp
  rw [CStarAlgebra.norm_le_iff_le_algebraMap M hC (Matrix.nonneg_iff_posSemidef.mpr hM), halg]
  refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · refine Matrix.IsHermitian.sub ?_ hM.1
    simp [Matrix.IsHermitian, Matrix.conjTranspose_smul]
  · have hq := hM.dotProduct_mulVec_nonneg x
    obtain ⟨-, him⟩ := Complex.le_def.mp hq
    have hreal : star x ⬝ᵥ (M *ᵥ x) = (((star x ⬝ᵥ (M *ᵥ x)).re : ℝ) : ℂ) := by
      apply Complex.ext <;> simp [← him]
    have hxx : star x ⬝ᵥ x = ((∑ i, ‖x i‖ ^ 2 : ℝ) : ℂ) := by
      rw [dotProduct, Complex.ofReal_sum]
      refine Finset.sum_congr rfl (fun i _ => ?_)
      simp [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    have hexp : star x ⬝ᵥ ((((C : ℝ) : ℂ) • (1 : Matrix n n ℂ) - M) *ᵥ x)
        = (((C * ∑ i, ‖x i‖ ^ 2 - (star x ⬝ᵥ (M *ᵥ x)).re : ℝ) : ℂ) : ℂ) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_smul, smul_eq_mul, hxx]
      conv_lhs => rw [hreal]
      push_cast
      ring
    rw [hexp, Complex.le_def]
    refine ⟨?_, by simp only [Complex.zero_im, Complex.ofReal_im]⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    linarith [h x]


theorem sum_swap13 {M : Type} [AddCommMonoid M] {A1 B1 B2 B3 : Type}
    [Fintype A1] [Fintype B1] [Fintype B2] [Fintype B3] (F : A1 → B1 → B2 → B3 → M) :
    (∑ a1, ∑ b1, ∑ b2, ∑ b3, F a1 b1 b2 b3)
      = ∑ b1, ∑ b2, ∑ b3, ∑ a1, F a1 b1 b2 b3 := by
  classical
  have hL : (∑ a1, ∑ b1, ∑ b2, ∑ b3, F a1 b1 b2 b3)
      = ∑ a1, ∑ q : B1 × B2 × B3, F a1 q.1 q.2.1 q.2.2 := by simp [Fintype.sum_prod_type]
  have hR : (∑ b1, ∑ b2, ∑ b3, ∑ a1, F a1 b1 b2 b3)
      = ∑ q : B1 × B2 × B3, ∑ a1, F a1 q.1 q.2.1 q.2.2 := by simp [Fintype.sum_prod_type]
  rw [hL, hR, Finset.sum_comm]

section Overlap

variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- **Almost-orthogonal overlap bound.**  If `v a` are unit vectors whose pairwise
inner products have modulus at most `kappa`, then for any `x` of norm at most one
the total squared overlap is at most `1 + kappa * (n - 1)`.

Proof: let `c a = ⟪v a, x⟫`, `S = ∑ ‖c a‖²` and `w = ∑ c a • v a`.  Then
`⟪w, x⟫ = S`, so `S ≤ ‖w‖` by Cauchy-Schwarz, while expanding `‖w‖²` and using
the overlap bound plus `(∑ ‖c a‖)² ≤ n S` gives `‖w‖² ≤ S (1 + kappa (n-1))`. -/
theorem sum_sq_overlap_le [Nonempty ι] (v : ι → E) (x : E) (kappa : ℝ) (hk : 0 ≤ kappa)
    (hv : ∀ a, ‖v a‖ = 1)
    (hoff : ∀ a b, a ≠ b → ‖⟪v a, v b⟫_ℂ‖ ≤ kappa) :
    ∑ a, ‖⟪v a, x⟫_ℂ‖ ^ 2
      ≤ (1 + kappa * ((Fintype.card ι : ℝ) - 1)) * ‖x‖ ^ 2 := by
  classical
  set c : ι → ℂ := fun a => ⟪v a, x⟫_ℂ with hc
  set S : ℝ := ∑ a, ‖c a‖ ^ 2 with hS
  set T : ℝ := ∑ a, ‖c a‖ with hT
  set w : E := ∑ a, c a • v a with hw
  have hS0 : 0 ≤ S := Finset.sum_nonneg (fun a _ => sq_nonneg _)
  have hT0 : 0 ≤ T := Finset.sum_nonneg (fun a _ => norm_nonneg _)
  have hn1 : (1 : ℝ) ≤ (Fintype.card ι : ℝ) := by
    exact_mod_cast Fintype.card_pos (α := ι)
  -- `⟪w, x⟫ = S`
  have hwx : ⟪w, x⟫_ℂ = (S : ℂ) := by
    rw [hw, sum_inner, hS]
    push_cast
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [inner_smul_left]
    exact RCLike.conj_mul _
  -- `S ≤ ‖w‖ * ‖x‖`
  have hSw : S ≤ ‖w‖ * ‖x‖ := by
    have h := norm_inner_le_norm (𝕜 := ℂ) w x
    rw [hwx] at h
    simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hS0] using h
  -- expansion of `⟪w, w⟫`
  have hvw : ∀ a, ⟪v a, w⟫_ℂ = ∑ b, c b * ⟪v a, v b⟫_ℂ := by
    intro a
    rw [hw, inner_sum]
    exact Finset.sum_congr rfl (fun b _ => inner_smul_right _ _ _)
  have hww : ⟪w, w⟫_ℂ = ∑ a, ∑ b, conj (c a) * (c b * ⟪v a, v b⟫_ℂ) := by
    conv_lhs => rw [hw]
    rw [sum_inner]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [inner_smul_left, hvw a, Finset.mul_sum]
  -- the entrywise bound on `‖w‖²`
  have hbound : ‖w‖ ^ 2 ≤ kappa * T ^ 2 + (1 - kappa) * S := by
    have h1 : ‖w‖ ^ 2 = ‖⟪w, w⟫_ℂ‖ := by
      rw [inner_self_eq_norm_sq_to_K]
      simp
    rw [h1, hww]
    have step : ∀ a b : ι, ‖conj (c a) * (c b * ⟪v a, v b⟫_ℂ)‖
        ≤ kappa * (‖c a‖ * ‖c b‖) + (if b = a then (1 - kappa) * ‖c a‖ ^ 2 else 0) := by
      intro a b
      have hnm : ‖conj (c a) * (c b * ⟪v a, v b⟫_ℂ)‖
          = ‖c a‖ * ‖c b‖ * ‖⟪v a, v b⟫_ℂ‖ := by
        simp [mul_assoc]
      rw [hnm]
      by_cases hba : b = a
      · subst hba
        have hself : ‖⟪v b, v b⟫_ℂ‖ = 1 := by
          rw [inner_self_eq_norm_sq_to_K, hv b]
          simp
        rw [hself, if_pos rfl]
        ring_nf
        nlinarith [sq_nonneg ‖c b‖]
      · rw [if_neg hba, add_zero]
        have := hoff a b (fun h => hba h.symm)
        have hcc : (0 : ℝ) ≤ ‖c a‖ * ‖c b‖ := by positivity
        calc ‖c a‖ * ‖c b‖ * ‖⟪v a, v b⟫_ℂ‖ ≤ ‖c a‖ * ‖c b‖ * kappa := by gcongr
          _ = kappa * (‖c a‖ * ‖c b‖) := by ring
    calc ‖∑ a, ∑ b, conj (c a) * (c b * ⟪v a, v b⟫_ℂ)‖
        ≤ ∑ a, ‖∑ b, conj (c a) * (c b * ⟪v a, v b⟫_ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ a, ∑ b, ‖conj (c a) * (c b * ⟪v a, v b⟫_ℂ)‖ :=
          Finset.sum_le_sum (fun a _ => norm_sum_le _ _)
      _ ≤ ∑ a, ∑ b, (kappa * (‖c a‖ * ‖c b‖)
            + (if b = a then (1 - kappa) * ‖c a‖ ^ 2 else 0)) :=
          Finset.sum_le_sum (fun a _ => Finset.sum_le_sum (fun b _ => step a b))
      _ = kappa * T ^ 2 + (1 - kappa) * S := by
          simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
            ← Finset.mul_sum, ← Finset.sum_mul]
          rw [hT, hS]
          ring
  -- Chebyshev / Cauchy-Schwarz on the moduli
  have hTS : T ^ 2 ≤ (Fintype.card ι : ℝ) * S := by
    have h := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι))
      (f := fun a => ‖c a‖)
    simpa [hT, hS] using h
  -- assemble
  have hfin : S * S ≤ S * ((1 + kappa * ((Fintype.card ι : ℝ) - 1)) * ‖x‖ ^ 2) := by
    calc S * S = S ^ 2 := (sq S).symm
      _ ≤ ‖w‖ ^ 2 * ‖x‖ ^ 2 := by
          nlinarith [hSw, hS0, norm_nonneg w, norm_nonneg x, sq_nonneg ‖x‖]
      _ ≤ (kappa * T ^ 2 + (1 - kappa) * S) * ‖x‖ ^ 2 := by
          nlinarith [hbound, sq_nonneg ‖x‖]
      _ ≤ (S * (1 + kappa * ((Fintype.card ι : ℝ) - 1))) * ‖x‖ ^ 2 := by
          refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
          nlinarith [hTS, hk]
      _ = S * ((1 + kappa * ((Fintype.card ι : ℝ) - 1)) * ‖x‖ ^ 2) := by ring
  show S ≤ (1 + kappa * ((Fintype.card ι : ℝ) - 1)) * ‖x‖ ^ 2
  rcases eq_or_lt_of_le hS0 with h0 | hpos
  · rw [← h0]
    have hnn : (0 : ℝ) ≤ kappa * ((Fintype.card ι : ℝ) - 1) := mul_nonneg hk (by linarith)
    exact mul_nonneg (by linarith) (sq_nonneg _)
  · exact le_of_mul_le_mul_left hfin hpos

/-- The same bound for plain coordinate vectors, with the inner product written out. -/
theorem sum_sq_overlap_le_pi {ι m : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [Fintype m] (v : ι → m → ℂ) (x : m → ℂ) (kappa : ℝ) (hk : 0 ≤ kappa)
    (hv : ∀ a, ∑ i, ‖v a i‖ ^ 2 = 1)
    (hoff : ∀ a b, a ≠ b → ‖∑ i, conj (v a i) * v b i‖ ≤ kappa) :
    ∑ a, ‖∑ i, conj (v a i) * x i‖ ^ 2
      ≤ (1 + kappa * ((Fintype.card ι : ℝ) - 1)) * ∑ i, ‖x i‖ ^ 2 := by
  classical
  have hinner : ∀ u y : m → ℂ,
      ⟪(WithLp.toLp 2 u : EuclideanSpace ℂ m), (WithLp.toLp 2 y : EuclideanSpace ℂ m)⟫_ℂ
        = ∑ i, conj (u i) * y i := by
    intro u y
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl (fun i _ => RCLike.inner_apply' _ _)
  have hnsq : ∀ u : m → ℂ, ‖(WithLp.toLp 2 u : EuclideanSpace ℂ m)‖ ^ 2 = ∑ i, ‖u i‖ ^ 2 :=
    fun u => EuclideanSpace.norm_sq_eq _
  have h := sum_sq_overlap_le (ι := ι) (E := EuclideanSpace ℂ m)
    (fun a => WithLp.toLp 2 (v a)) (WithLp.toLp 2 x) kappa hk
    (fun a => by
      have h1 : ‖(WithLp.toLp 2 (v a) : EuclideanSpace ℂ m)‖ ^ 2 = 1 := by
        rw [hnsq, hv a]
      nlinarith [norm_nonneg (WithLp.toLp 2 (v a) : EuclideanSpace ℂ m), h1])
    (fun a b hab => by rw [hinner]; exact hoff a b hab)
  rw [hnsq] at h
  simpa only [hinner] using h

end Overlap

end OpNormTK

namespace IV1

open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P57
open OpNormTK

/-- Reorder a four-fold sum from `(u1,u2,v1,v2)` to `(u2,v2,u1,v1)`. -/
theorem sum4_reorder {L R : Type} [Fintype L] [Fintype R] (g : L → R → L → R → ℂ) :
    (∑ u1 : L, ∑ u2 : R, ∑ v1 : L, ∑ v2 : R, g u1 u2 v1 v2)
      = ∑ u2 : R, ∑ v2 : R, ∑ u1 : L, ∑ v1 : L, g u1 u2 v1 v2 := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u2 _ => ?_)
  rw [show (∑ u1 : L, ∑ v1 : L, ∑ v2 : R, g u1 u2 v1 v2)
      = ∑ u1 : L, ∑ v2 : R, ∑ v1 : L, g u1 u2 v1 v2 from
    Finset.sum_congr rfl (fun u1 _ => Finset.sum_comm)]
  rw [Finset.sum_comm]

/-- Swap two blocks of two nested sums. -/
theorem sum_swap22 {M : Type} [AddCommMonoid M] {A1 A2 B1 B2 : Type}
    [Fintype A1] [Fintype A2] [Fintype B1] [Fintype B2] (F : A1 → A2 → B1 → B2 → M) :
    (∑ a1, ∑ a2, ∑ b1, ∑ b2, F a1 a2 b1 b2)
      = ∑ b1, ∑ b2, ∑ a1, ∑ a2, F a1 a2 b1 b2 := by
  classical
  have hL : (∑ a1, ∑ a2, ∑ b1, ∑ b2, F a1 a2 b1 b2)
      = ∑ p : A1 × A2, ∑ q : B1 × B2, F p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
  have hR : (∑ b1, ∑ b2, ∑ a1, ∑ a2, F a1 a2 b1 b2)
      = ∑ q : B1 × B2, ∑ p : A1 × A2, F p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
  rw [hL, hR, Finset.sum_comm]

/-- Move one inner sum outside a block of two. -/
theorem sum_swap21 {M : Type} [AddCommMonoid M] {A1 A2 B1 : Type}
    [Fintype A1] [Fintype A2] [Fintype B1] (F : A1 → A2 → B1 → M) :
    (∑ a1, ∑ a2, ∑ b1, F a1 a2 b1) = ∑ b1, ∑ a1, ∑ a2, F a1 a2 b1 := by
  classical
  have hL : (∑ a1, ∑ a2, ∑ b1, F a1 a2 b1)
      = ∑ p : A1 × A2, ∑ b1, F p.1 p.2 b1 := by simp [Fintype.sum_prod_type]
  have hR : (∑ b1, ∑ a1, ∑ a2, F a1 a2 b1)
      = ∑ b1, ∑ p : A1 × A2, F p.1 p.2 b1 := by simp [Fintype.sum_prod_type]
  rw [hL, hR, Finset.sum_comm]

/-- Alice's effect contracted against her half of the resource: the paper's `τ^{a,α}`,
an operator on Bob's half. Note this is indexed by the basis label `a`, which is exactly
the paper's "WLOG Alice's POVM depends on `a`" — here it is forced, not assumed. -/
def tau {d l r : ℕ} (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ)
    (a : Fin (d+1)) (alpha : Fin s.alpha) : Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun u2 v2 => ∑ u1 : Fin l, ∑ v1 : Fin l,
    eta (v1, v2) (u1, u2) * s.alice alpha (a, u1) (a, v1)

/-- **Step 2.** The diagonal label blocks of the induced effect factor through `τ`. -/
theorem instantEffect_diag {d l r : ℕ} (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (x : Fin d)
    (a : Fin (d+1)) (y z : Fin d) :
    instantEffect s eta x (a, y) (a, z)
      = ∑ alpha, ∑ beta, if s.output alpha beta = x then
          ∑ u2 : Fin r, ∑ v2 : Fin r,
            tau s eta a alpha u2 v2 * s.bob beta (y, u2) (z, v2) else 0 := by
  classical
  simp only [instantEffect]
  refine Finset.sum_congr rfl (fun alpha _ => Finset.sum_congr rfl (fun beta _ => ?_))
  by_cases h : s.output alpha beta = x
  · rw [if_pos h, if_pos h]
    simp only [Fintype.sum_prod_type]
    rw [sum4_reorder (fun u1 u2 v1 v2 =>
      eta (v1, v2) (u1, u2) * s.alice alpha (a, u1) (a, v1) * s.bob beta (y, u2) (z, v2))]
    refine Finset.sum_congr rfl (fun u2 _ => Finset.sum_congr rfl (fun v2 _ => ?_))
    rw [tau, Matrix.of_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun u1 _ => ?_)
    rw [Finset.sum_mul]
  · rw [if_neg h, if_neg h]

/-- Pairing any operator against the MUB effect picks out the diagonal label blocks and
sandwiches each against the corresponding basis column. -/
theorem trace_mul_mubEffect {d : ℕ} (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin d) (A : Matrix (Fin (d+1) × Fin d) (Fin (d+1) × Fin d) ℂ) :
    (A * mubEffect U x).trace
      = ∑ a : Fin (d+1), ∑ y : Fin d, ∑ z : Fin d,
          A (a, y) (a, z) * (U a : Matrix (Fin d) (Fin d) ℂ) z x
            * conj ((U a : Matrix (Fin d) (Fin d) ℂ) y x) := by
  classical
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Matrix.mul_apply, mubEffect]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun y _ => ?_))
  rw [Fintype.sum_prod_type]
  refine (Finset.sum_eq_single a (fun b _ hb => ?_) (fun hk => absurd (Finset.mem_univ a) hk)).trans ?_
  · exact Finset.sum_eq_zero (fun z _ => by rw [if_neg hb, mul_zero])
  · exact Finset.sum_congr rfl (fun z _ => by rw [if_pos rfl]; ring)

variable {d l r : ℕ}

/-- The label-`a` diagonal block of one of Alice's effects, as an operator on her half of
the resource. The paper assumes "WLOG" that Alice measures `A'` with an `a`-dependent POVM;
here that is forced by the index structure rather than assumed. -/
def aliceBlock (s : InstantMeasurement (d+1) d l r d) (a : Fin (d+1))
    (alpha : Fin s.alpha) : Matrix (Fin l) (Fin l) ℂ :=
  (s.alice alpha).submatrix (fun u => (a, u)) (fun u => (a, u))

/-- Each diagonal block family is itself a POVM on Alice's half of the resource. -/
theorem aliceBlock_isPOVM (s : InstantMeasurement (d+1) d l r d) (a : Fin (d+1)) :
    (∀ alpha, (aliceBlock s a alpha).PosSemidef) ∧ ∑ alpha, aliceBlock s a alpha = 1 := by
  classical
  refine ⟨fun alpha => ?_, ?_⟩
  · exact (s.alice_povm.1 alpha).submatrix _
  · ext u v
    rw [Matrix.sum_apply]
    have hcomp : ∑ alpha, s.alice alpha ((a, u)) ((a, v))
        = (1 : Matrix (Fin (d+1) × Fin l) (Fin (d+1) × Fin l) ℂ) ((a, u)) ((a, v)) := by
      rw [← Matrix.sum_apply, s.alice_povm.2]
    calc ∑ alpha, aliceBlock s a alpha u v
        = ∑ alpha, s.alice alpha ((a, u)) ((a, v)) := rfl
      _ = (1 : Matrix (Fin (d+1) × Fin l) (Fin (d+1) × Fin l) ℂ) ((a, u)) ((a, v)) := hcomp
      _ = (1 : Matrix (Fin l) (Fin l) ℂ) u v := by
          simp only [Matrix.one_apply, Prod.mk.injEq, true_and]

/-- Move a block of two inner sums outside a block of three outer sums. -/
theorem sum_swap32 {A1 A2 A3 B1 B2 : Type}
    [Fintype A1] [Fintype A2] [Fintype A3] [Fintype B1] [Fintype B2]
    (F : A1 → A2 → A3 → B1 → B2 → ℂ) :
    (∑ a1, ∑ a2, ∑ a3, ∑ b1, ∑ b2, F a1 a2 a3 b1 b2)
      = ∑ b1, ∑ b2, ∑ a1, ∑ a2, ∑ a3, F a1 a2 a3 b1 b2 := by
  classical
  have hL : (∑ a1, ∑ a2, ∑ a3, ∑ b1, ∑ b2, F a1 a2 a3 b1 b2)
      = ∑ p : A1 × A2 × A3, ∑ q : B1 × B2, F p.1 p.2.1 p.2.2 q.1 q.2 := by
    simp [Fintype.sum_prod_type]
  have hR : (∑ b1, ∑ b2, ∑ a1, ∑ a2, ∑ a3, F a1 a2 a3 b1 b2)
      = ∑ q : B1 × B2, ∑ p : A1 × A2 × A3, F p.1 p.2.1 p.2.2 q.1 q.2 := by
    simp [Fintype.sum_prod_type]
  rw [hL, hR, Finset.sum_comm]

/-- Pull a loop-invariant guard out of three nested sums. -/
theorem sum3_if {A1 A2 A3 : Type} [Fintype A1] [Fintype A2] [Fintype A3]
    (c : Prop) [Decidable c] (g : A1 → A2 → A3 → ℂ) :
    (∑ a1, ∑ a2, ∑ a3, if c then g a1 a2 a3 else 0)
      = if c then ∑ a1, ∑ a2, ∑ a3, g a1 a2 a3 else 0 := by
  split <;> simp

/-- Summing a guarded outcome weight over all outcomes substitutes the protocol's output. -/
theorem sum_collapse {X A B : Type} [Fintype X] [Fintype A] [Fintype B] [DecidableEq X]
    (g : A → B → X) (f : X → A → B → ℂ) :
    (∑ x : X, ∑ alpha : A, ∑ beta : B, if g alpha beta = x then f x alpha beta else 0)
      = ∑ alpha : A, ∑ beta : B, f (g alpha beta) alpha beta := by
  classical
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun alpha _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun beta _ => ?_)
  simp

/-- **Steps 1+2 combined.** The per-outcome Born weight, fully expanded. -/
theorem trace_instantEffect_mubEffect (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (x : Fin d) :
    (instantEffect s eta x * mubEffect U x).trace
      = ∑ a : Fin (d+1), ∑ y : Fin d, ∑ z : Fin d,
          (∑ alpha, ∑ beta, if s.output alpha beta = x then
              ∑ u2 : Fin r, ∑ v2 : Fin r,
                tau s eta a alpha u2 v2 * s.bob beta (y, u2) (z, v2) else 0)
            * (U a : Matrix (Fin d) (Fin d) ℂ) z x
            * conj ((U a : Matrix (Fin d) (Fin d) ℂ) y x) := by
  rw [trace_mul_mubEffect]
  exact Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun y _ =>
    Finset.sum_congr rfl (fun z _ => by rw [instantEffect_diag])))

/-- **The success probability, fully expanded.** Summing the Born weights over outcomes
collapses the guard and substitutes the protocol's output map. -/
theorem mubSuccess_expand (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) :
    (∑ x : Fin d, (instantEffect s eta x * mubEffect U x).trace)
      = ∑ alpha, ∑ beta, ∑ a : Fin (d+1), ∑ y : Fin d, ∑ z : Fin d,
          (∑ u2 : Fin r, ∑ v2 : Fin r,
              tau s eta a alpha u2 v2 * s.bob beta (y, u2) (z, v2))
            * (U a : Matrix (Fin d) (Fin d) ℂ) z (s.output alpha beta)
            * conj ((U a : Matrix (Fin d) (Fin d) ℂ) y (s.output alpha beta)) := by
  classical
  have hpush : ∀ (x : Fin d) (a : Fin (d+1)) (y z : Fin d),
      (∑ alpha, ∑ beta, if s.output alpha beta = x then
          ∑ u2 : Fin r, ∑ v2 : Fin r,
            tau s eta a alpha u2 v2 * s.bob beta (y, u2) (z, v2) else 0)
        * (U a : Matrix (Fin d) (Fin d) ℂ) z x
        * conj ((U a : Matrix (Fin d) (Fin d) ℂ) y x)
      = ∑ alpha, ∑ beta, (if s.output alpha beta = x then
          (∑ u2 : Fin r, ∑ v2 : Fin r,
              tau s eta a alpha u2 v2 * s.bob beta (y, u2) (z, v2))
            * (U a : Matrix (Fin d) (Fin d) ℂ) z x
            * conj ((U a : Matrix (Fin d) (Fin d) ℂ) y x) else 0) := by
    intro x a y z
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun alpha _ => ?_)
    rw [Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl (fun beta _ => ?_)
    split <;> simp
  have hx : ∀ x : Fin d, (instantEffect s eta x * mubEffect U x).trace
      = ∑ alpha, ∑ beta, if s.output alpha beta = x then
          (∑ a : Fin (d+1), ∑ y : Fin d, ∑ z : Fin d,
            (∑ u2 : Fin r, ∑ v2 : Fin r,
                tau s eta a alpha u2 v2 * s.bob beta (y, u2) (z, v2))
              * (U a : Matrix (Fin d) (Fin d) ℂ) z x
              * conj ((U a : Matrix (Fin d) (Fin d) ℂ) y x)) else 0 := by
    intro x
    rw [trace_instantEffect_mubEffect]
    rw [Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun y _ =>
      Finset.sum_congr rfl (fun z _ => hpush x a y z)))]
    rw [sum_swap32 (fun a y z alpha beta =>
      (if s.output alpha beta = x then
        (∑ u2 : Fin r, ∑ v2 : Fin r,
            tau s eta a alpha u2 v2 * s.bob beta (y, u2) (z, v2))
          * (U a : Matrix (Fin d) (Fin d) ℂ) z x
          * conj ((U a : Matrix (Fin d) (Fin d) ℂ) y x) else 0))]
    exact Finset.sum_congr rfl (fun alpha _ => Finset.sum_congr rfl (fun beta _ =>
      sum3_if _ _))
  rw [Finset.sum_congr rfl (fun x _ => hx x)]
  exact sum_collapse _ _

/-- The rank-one projector onto column `g` of `U`: the MUB basis vector `|e^a_g⟩`. -/
def proj (U : Matrix.unitaryGroup (Fin d) ℂ) (g : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun z y => (U : Matrix (Fin d) (Fin d) ℂ) z g
    * conj ((U : Matrix (Fin d) (Fin d) ℂ) y g)

theorem proj_posSemidef (U : Matrix.unitaryGroup (Fin d) ℂ) (g : Fin d) :
    (proj U g).PosSemidef := by
  classical
  set W : Matrix (Fin d) Unit ℂ :=
    Matrix.of fun z _ => (U : Matrix (Fin d) (Fin d) ℂ) z g with hW
  have hfac : proj U g = W * Wᴴ := by
    ext z y
    rw [Matrix.mul_apply]
    simp [hW, proj, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [hfac]
  have h := Matrix.posSemidef_conjTranspose_mul_self (Wᴴ)
  rwa [Matrix.conjTranspose_conjTranspose] at h

/-- **The Kronecker form of one Born term.** Note the transpose on `tau`: with the mission's
index order the operator paired against Bob's effect is `tauᵀ`, not `tau`. -/
theorem trace_kron_eq {d l r : ℕ} (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ)
    (a : Fin (d+1)) (alpha : Fin s.alpha) (beta : Fin s.beta) (g : Fin d) :
    (s.bob beta * (proj (U a) g ⊗ₖ (tau s eta a alpha)ᵀ)).trace
      = ∑ y : Fin d, ∑ z : Fin d,
          (∑ u2 : Fin r, ∑ v2 : Fin r,
              tau s eta a alpha u2 v2 * s.bob beta (y, u2) (z, v2))
            * (U a : Matrix (Fin d) (Fin d) ℂ) z g
            * conj ((U a : Matrix (Fin d) (Fin d) ℂ) y g) := by
  classical
  have hR : (s.bob beta * (proj (U a) g ⊗ₖ (tau s eta a alpha)ᵀ)).trace
      = ∑ y : Fin d, ∑ u2 : Fin r, ∑ z : Fin d, ∑ v2 : Fin r,
          s.bob beta (y, u2) (z, v2)
            * (proj (U a) g z y * tau s eta a alpha u2 v2) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
      Matrix.kronecker_apply, Matrix.transpose_apply]
  rw [hR]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun z _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun u2 _ => ?_)
  rw [Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl (fun v2 _ => ?_)
  simp only [proj, Matrix.of_apply]
  ring

/-- **`tau` is positive semidefinite.** The paper takes this for granted; it needs the
positivity of `eta` and of Alice's effect, coupled through a trace pairing. -/
theorem tau_posSemidef {d l r : ℕ} (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (heta : eta.PosSemidef)
    (a : Fin (d+1)) (alpha : Fin s.alpha) : (tau s eta a alpha).PosSemidef := by
  classical
  have hE : (aliceBlock s a alpha).PosSemidef := (s.alice_povm.1 alpha).submatrix _
  have hetaA : ∀ p q, conj (eta q p) = eta p q := by
    intro p q
    have h := congrFun (congrFun heta.1 p) q
    simpa [Matrix.conjTranspose_apply] using h
  have hEA : ∀ p q, conj (s.alice alpha q p) = s.alice alpha p q := by
    intro p q
    have h := congrFun (congrFun (s.alice_povm.1 alpha).1 p) q
    simpa [Matrix.conjTranspose_apply] using h
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · ext u2 v2
    simp only [Matrix.conjTranspose_apply, tau, Matrix.of_apply, star_sum, RCLike.star_def,
      map_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun v1 _ => ?_))
    rw [hetaA, hEA]
  · set Hp : Matrix (Fin l) (Fin l) ℂ := Matrix.of fun v1 u1 =>
      ∑ u2 : Fin r, ∑ v2 : Fin r, conj (x u2) * eta (v1, v2) (u1, u2) * x v2 with hHpd
    have hHp : Hp.PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun c => ?_)
      · ext v1 u1
        simp only [Matrix.conjTranspose_apply, hHpd, Matrix.of_apply, star_sum, RCLike.star_def,
          map_mul, Complex.conj_conj]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun u2 _ => Finset.sum_congr rfl (fun v2 _ => ?_))
        rw [hetaA]
        ring
      · set w : (Fin l × Fin r) → ℂ := fun p => c p.1 * conj (x p.2) with hwd
        have hkey : star c ⬝ᵥ (Hp *ᵥ c) = star w ⬝ᵥ (eta *ᵥ w) := by
          have hL : star c ⬝ᵥ (Hp *ᵥ c)
              = ∑ v1 : Fin l, ∑ u1 : Fin l, ∑ u2 : Fin r, ∑ v2 : Fin r,
                  conj (c v1) * conj (x u2) * eta (v1, v2) (u1, u2) * x v2 * c u1 := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, hHpd,
              Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl (fun v1 _ => Finset.sum_congr rfl (fun u1 _ =>
              Finset.sum_congr rfl (fun u2 _ => Finset.sum_congr rfl (fun v2 _ => by ring))))
          have hR : star w ⬝ᵥ (eta *ᵥ w)
              = ∑ v1 : Fin l, ∑ v2 : Fin r, ∑ u1 : Fin l, ∑ u2 : Fin r,
                  conj (c v1) * conj (x u2) * eta (v1, v2) (u1, u2) * x v2 * c u1 := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, hwd,
              Fintype.sum_prod_type, map_mul, Complex.conj_conj, Finset.mul_sum, Finset.sum_mul]
            exact Finset.sum_congr rfl (fun v1 _ => Finset.sum_congr rfl (fun v2 _ =>
              Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun u2 _ => by ring))))
          rw [hL, hR]
          exact Finset.sum_congr rfl (fun v1 _ => sum_swap21 _)
        rw [hkey]
        exact heta.dotProduct_mulVec_nonneg w
    have hq : star x ⬝ᵥ (tau s eta a alpha *ᵥ x) = (aliceBlock s a alpha * Hp).trace := by
      have hL : star x ⬝ᵥ (tau s eta a alpha *ᵥ x)
          = ∑ u2 : Fin r, ∑ v2 : Fin r, ∑ u1 : Fin l, ∑ v1 : Fin l,
              conj (x u2) * (eta (v1, v2) (u1, u2) * s.alice alpha (a, u1) (a, v1)) * x v2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, tau,
          Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun u2 _ => Finset.sum_congr rfl (fun v2 _ =>
          Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun v1 _ => by ring))))
      have hR : (aliceBlock s a alpha * Hp).trace
          = ∑ u1 : Fin l, ∑ v1 : Fin l, ∑ u2 : Fin r, ∑ v2 : Fin r,
              conj (x u2) * (eta (v1, v2) (u1, u2) * s.alice alpha (a, u1) (a, v1)) * x v2 := by
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, aliceBlock,
          Matrix.submatrix_apply, hHpd, Matrix.of_apply, Finset.mul_sum, Finset.sum_mul]
        exact Finset.sum_congr rfl (fun u1 _ => Finset.sum_congr rfl (fun v1 _ =>
          Finset.sum_congr rfl (fun u2 _ => Finset.sum_congr rfl (fun v2 _ => by ring))))
      rw [hL, hR]
      exact sum_swap22 _
    rw [hq]
    exact trace_mul_nonneg_C _ _ hE hHp

/-- **`M_β`**: the paper's operator collecting Bob's outcome-`β` weights across Alice's
labels and outcomes. The coefficients are real because each `tau` is positive semidefinite. -/
def Mb {d l r : ℕ} (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (beta : Fin s.beta) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ a : Fin (d+1), ∑ alpha : Fin s.alpha,
    (((tau s eta a alpha).trace.re : ℝ) : ℂ) • proj (U a) (s.output alpha beta)

/-- **The Steps 1-4 reduction, assembled.** The MUB success weight is bounded by the
pairing of Bob's reduced effects against the operators `M_β`. -/
theorem mubSuccess_le_Mb {d l r : ℕ} (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (heta : eta.PosSemidef) :
    (∑ x : Fin d, (instantEffect s eta x * mubEffect U x).trace).re
      ≤ ∑ beta : Fin s.beta, (traceRight (s.bob beta) * Mb U s eta beta).trace.re := by
  classical
  have hexp : (∑ x : Fin d, (instantEffect s eta x * mubEffect U x).trace)
      = ∑ alpha : Fin s.alpha, ∑ beta : Fin s.beta, ∑ a : Fin (d+1),
          (s.bob beta * (proj (U a) (s.output alpha beta)
            ⊗ₖ (tau s eta a alpha)ᵀ)).trace := by
    rw [mubSuccess_expand]
    exact Finset.sum_congr rfl (fun alpha _ => Finset.sum_congr rfl (fun beta _ =>
      Finset.sum_congr rfl (fun a _ =>
        (trace_kron_eq U s eta a alpha beta (s.output alpha beta)).symm)))
  have hbound : ∀ (alpha : Fin s.alpha) (beta : Fin s.beta) (a : Fin (d+1)),
      (s.bob beta * (proj (U a) (s.output alpha beta) ⊗ₖ (tau s eta a alpha)ᵀ)).trace.re
        ≤ (tau s eta a alpha).trace.re
            * (traceRight (s.bob beta) * proj (U a) (s.output alpha beta)).trace.re := by
    intro alpha beta a
    have h := trace_mul_kronecker_le (s.bob beta) (proj (U a) (s.output alpha beta))
      ((tau s eta a alpha)ᵀ) (s.bob_povm.1 beta) (proj_posSemidef (U a) _)
      (Matrix.posSemidef_transpose_iff.mpr (tau_posSemidef s eta heta a alpha))
    rwa [Matrix.trace_transpose] at h
  have hMb : ∀ beta : Fin s.beta, (traceRight (s.bob beta) * Mb U s eta beta).trace.re
      = ∑ a : Fin (d+1), ∑ alpha : Fin s.alpha, (tau s eta a alpha).trace.re
          * (traceRight (s.bob beta) * proj (U a) (s.output alpha beta)).trace.re := by
    intro beta
    rw [Mb, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl (fun alpha _ => ?_)
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  rw [hexp, Complex.re_sum]
  calc ∑ alpha : Fin s.alpha, (∑ beta : Fin s.beta, ∑ a : Fin (d+1),
          (s.bob beta * (proj (U a) (s.output alpha beta)
            ⊗ₖ (tau s eta a alpha)ᵀ)).trace).re
      ≤ ∑ alpha : Fin s.alpha, ∑ beta : Fin s.beta, ∑ a : Fin (d+1),
          (tau s eta a alpha).trace.re
            * (traceRight (s.bob beta) * proj (U a) (s.output alpha beta)).trace.re := by
        refine Finset.sum_le_sum (fun alpha _ => ?_)
        rw [Complex.re_sum]
        refine Finset.sum_le_sum (fun beta _ => ?_)
        rw [Complex.re_sum]
        exact Finset.sum_le_sum (fun a _ => hbound alpha beta a)
    _ = ∑ beta : Fin s.beta, ∑ a : Fin (d+1), ∑ alpha : Fin s.alpha,
          (tau s eta a alpha).trace.re
            * (traceRight (s.bob beta) * proj (U a) (s.output alpha beta)).trace.re :=
        (sum_swap21 (fun (beta : Fin s.beta) (a : Fin (d+1)) (alpha : Fin s.alpha) =>
          (tau s eta a alpha).trace.re
            * (traceRight (s.bob beta) * proj (U a) (s.output alpha beta)).trace.re)).symm
    _ = ∑ beta : Fin s.beta, (traceRight (s.bob beta) * Mb U s eta beta).trace.re :=
        Finset.sum_congr rfl (fun beta _ => (hMb beta).symm)

/-- **Step 6's denominator.** Bob's reduced effects have total trace `d·r`. -/
theorem sum_trace_redB {d l r : ℕ} (s : InstantMeasurement (d+1) d l r d) :
    ∑ beta : Fin s.beta, (QAlgorithms.traceRight (s.bob beta)).trace = (d : ℂ) * (r : ℂ) := by
  classical
  rw [Finset.sum_congr rfl (fun beta _ => traceRight_trace (s.bob beta)),
    ← Matrix.trace_sum, s.bob_povm.2, Matrix.trace_one]
  simp [Fintype.card_prod]

/-- The success probability, with both normalizations pulled out. -/
theorem mubSuccess_eq {d l r : ℕ} (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) :
    mubSuccess U s eta
      = (d : ℝ)⁻¹ * ((d : ℝ) + 1)⁻¹
          * (∑ x : Fin d, (instantEffect s eta x * mubEffect U x).trace).re := by
  classical
  have hterm : ∀ x : Fin d, effectProb (instantEffect s eta x) (mubState U x)
      = ((d : ℝ) + 1)⁻¹ * (instantEffect s eta x * mubEffect U x).trace.re := by
    intro x
    rw [effectProb, mubState, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      show ((d : ℂ) + 1)⁻¹ = (((((d : ℝ) + 1)⁻¹ : ℝ)) : ℂ) by push_cast; ring,
      Complex.re_ofReal_mul]
  rw [mubSuccess, Finset.sum_congr rfl (fun x _ => hterm x), ← Finset.mul_sum,
    ← Complex.re_sum, ← mul_assoc]

/-- **The whole theorem, reduced to a uniform bound on `‖M_β‖`.** Everything except the
norm bound itself is discharged here. -/
theorem mubSuccess_le_of_norm_bound {d l r : ℕ}
    (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (heta : eta.PosSemidef)
    (C : ℝ) (hb : ∀ beta : Fin s.beta, ‖Mb U s eta beta‖ ≤ C) :
    mubSuccess U s eta ≤ (d : ℝ)⁻¹ * ((d : ℝ) + 1)⁻¹ * (C * ((d : ℝ) * (r : ℝ))) := by
  classical
  have hredP : ∀ beta : Fin s.beta, (QAlgorithms.traceRight (s.bob beta)).PosSemidef :=
    fun beta => traceRight_posSemidef _ (s.bob_povm.1 beta)
  have htn : ∀ beta : Fin s.beta, (0 : ℝ) ≤ (QAlgorithms.traceRight (s.bob beta)).trace.re := by
    intro beta
    simpa using (Complex.le_def.mp (hredP beta).trace_nonneg).1
  have hstep : ∀ beta : Fin s.beta,
      (QAlgorithms.traceRight (s.bob beta) * Mb U s eta beta).trace.re
        ≤ C * (QAlgorithms.traceRight (s.bob beta)).trace.re := by
    intro beta
    exact le_trans (trace_mul_le _ _ (hredP beta))
      (mul_le_mul_of_nonneg_right (hb beta) (htn beta))
  have hsum : ∑ beta : Fin s.beta, (QAlgorithms.traceRight (s.bob beta)).trace.re
      = (d : ℝ) * (r : ℝ) := by
    have h : (∑ beta : Fin s.beta, (QAlgorithms.traceRight (s.bob beta)).trace).re
        = ((d : ℂ) * (r : ℂ)).re := by rw [sum_trace_redB s]
    rw [Complex.re_sum] at h
    simpa using h
  have hcoef : (0 : ℝ) ≤ (d : ℝ)⁻¹ * ((d : ℝ) + 1)⁻¹ := by positivity
  have htail : ∑ beta : Fin s.beta,
      (QAlgorithms.traceRight (s.bob beta) * Mb U s eta beta).trace.re
        ≤ C * ((d : ℝ) * (r : ℝ)) := by
    calc ∑ beta : Fin s.beta,
          (QAlgorithms.traceRight (s.bob beta) * Mb U s eta beta).trace.re
        ≤ ∑ beta : Fin s.beta, C * (QAlgorithms.traceRight (s.bob beta)).trace.re :=
          Finset.sum_le_sum (fun beta _ => hstep beta)
      _ = C * ∑ beta : Fin s.beta, (QAlgorithms.traceRight (s.bob beta)).trace.re := by
          rw [Finset.mul_sum]
      _ = C * ((d : ℝ) * (r : ℝ)) := by rw [hsum]
  rw [mubSuccess_eq]
  exact mul_le_mul_of_nonneg_left
    (le_trans (mubSuccess_le_Mb U s eta heta) htail) hcoef

/-- The final arithmetic: the paper's Step-5 constant `(d+2)/√d + 1` suffices for the
target bound `2r/√d`. Reduces to `√d ≤ d`. -/
theorem final_arith (d r : ℕ) (hd : 0 < d) :
    (d : ℝ)⁻¹ * ((d : ℝ) + 1)⁻¹
        * ((((d : ℝ) + 2) / Real.sqrt (d : ℝ) + 1) * ((d : ℝ) * (r : ℝ)))
      ≤ 2 * (r : ℝ) / Real.sqrt (d : ℝ) := by
  have hdR : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd0 : (0 : ℝ) < (d : ℝ) := by linarith
  have hs : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd0
  have hss : Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) = (d : ℝ) :=
    Real.mul_self_sqrt (le_of_lt hd0)
  have hsle : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by nlinarith [hss, hs]
  have hrR : (0 : ℝ) ≤ (r : ℝ) := Nat.cast_nonneg r
  have key : ((d : ℝ) + 2) / Real.sqrt (d : ℝ) + 1
      ≤ 2 * ((d : ℝ) + 1) / Real.sqrt (d : ℝ) := by
    have h1 : ((d : ℝ) + 2) / Real.sqrt (d : ℝ) + 1
        = ((d : ℝ) + 2 + Real.sqrt (d : ℝ)) / Real.sqrt (d : ℝ) := by
      field_simp
    rw [h1]
    gcongr
    nlinarith [hsle, hs]
  have hco : (0 : ℝ) ≤ (d : ℝ)⁻¹ * ((d : ℝ) + 1)⁻¹ := by positivity
  have hdr : (0 : ℝ) ≤ (d : ℝ) * (r : ℝ) := by positivity
  calc (d : ℝ)⁻¹ * ((d : ℝ) + 1)⁻¹
          * ((((d : ℝ) + 2) / Real.sqrt (d : ℝ) + 1) * ((d : ℝ) * (r : ℝ)))
      ≤ (d : ℝ)⁻¹ * ((d : ℝ) + 1)⁻¹
          * ((2 * ((d : ℝ) + 1) / Real.sqrt (d : ℝ)) * ((d : ℝ) * (r : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right key hdr) hco
    _ = 2 * (r : ℝ) / Real.sqrt (d : ℝ) := by
        field_simp

/-- **Theorem IV.1, conditional on the one remaining step.** Given the paper's Step-5
bound on `‖M_β‖`, the target follows. -/
theorem instantaneous_identification_bound_of_step5 {d l r : ℕ} (hd : 0 < d)
    (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (heta : eta.PosSemidef)
    (hstep5 : ∀ beta : Fin s.beta,
      ‖Mb U s eta beta‖ ≤ ((d : ℝ) + 2) / Real.sqrt (d : ℝ) + 1) :
    mubSuccess U s eta ≤ 2 * (r : ℝ) / Real.sqrt (d : ℝ) :=
  le_trans (mubSuccess_le_of_norm_bound U s eta heta _ hstep5) (final_arith d r hd)

/-! ### Step 5 -/

/-- The quadratic form of a rank-one projector is the squared overlap. -/
theorem quadForm_proj (U : Matrix.unitaryGroup (Fin d) ℂ) (g : Fin d) (x : Fin d → ℂ) :
    star x ⬝ᵥ (proj U g *ᵥ x)
      = ((‖∑ i, conj ((U : Matrix (Fin d) (Fin d) ℂ) i g) * x i‖ ^ 2 : ℝ) : ℂ) := by
  classical
  set c : ℂ := ∑ i, conj ((U : Matrix (Fin d) (Fin d) ℂ) i g) * x i with hcd
  have hL : star x ⬝ᵥ (proj U g *ᵥ x)
      = ∑ z, ∑ y, conj (x z) * ((U : Matrix (Fin d) (Fin d) ℂ) z g
          * conj ((U : Matrix (Fin d) (Fin d) ℂ) y g) * x y) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def, proj, Matrix.of_apply,
      Finset.mul_sum]
  have hR : c * conj c
      = ∑ z, ∑ y, conj (x z) * ((U : Matrix (Fin d) (Fin d) ℂ) z g
          * conj ((U : Matrix (Fin d) (Fin d) ℂ) y g) * x y) := by
    rw [hcd, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun y _ => ?_)
    simp only [map_mul, Complex.conj_conj]
    ring
  rw [hL, ← hR, RCLike.mul_conj]
  norm_cast

/-- The total weight of Alice's labels at a fixed basis label is the trace of the resource. -/
theorem tau_sum_trace (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (a : Fin (d+1)) :
    ∑ alpha, (tau s eta a alpha).trace = eta.trace := by
  classical
  have hpovm : ∀ u1 v1 : Fin l, (∑ alpha, s.alice alpha (a, u1) (a, v1))
      = if u1 = v1 then (1 : ℂ) else 0 := by
    intro u1 v1
    rw [← Matrix.sum_apply, s.alice_povm.2]
    simp [Matrix.one_apply, Prod.mk.injEq]
  have h1 : ∑ alpha, (tau s eta a alpha).trace
      = ∑ alpha, ∑ u2, ∑ u1, ∑ v1,
          eta (v1, u2) (u1, u2) * s.alice alpha (a, u1) (a, v1) := by
    refine Finset.sum_congr rfl (fun alpha _ => ?_)
    simp only [Matrix.trace, Matrix.diag_apply, tau, Matrix.of_apply]
  rw [h1, sum_swap13]
  have h2 : ∀ u2 : Fin r, ∀ u1 v1 : Fin l,
      (∑ alpha, eta (v1, u2) (u1, u2) * s.alice alpha (a, u1) (a, v1))
        = if u1 = v1 then eta (v1, u2) (u1, u2) else 0 := by
    intro u2 u1 v1
    rw [← Finset.mul_sum, hpovm]
    split <;> simp
  rw [Finset.sum_congr rfl (fun u2 _ => Finset.sum_congr rfl (fun u1 _ =>
    Finset.sum_congr rfl (fun v1 _ => h2 u2 u1 v1)))]
  have h3 : ∀ u2 : Fin r, ∀ u1 : Fin l,
      (∑ v1, if u1 = v1 then eta (v1, u2) (u1, u2) else 0) = eta (u1, u2) (u1, u2) := by
    intro u2 u1
    simp
  rw [Finset.sum_congr rfl (fun u2 _ => Finset.sum_congr rfl (fun u1 _ => h3 u2 u1))]
  rw [Matrix.trace]
  simp only [Matrix.diag_apply, Fintype.sum_prod_type]
  exact Finset.sum_comm

/-- Squared overlap of `x` with column `g` of basis `a`. -/
def ov (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d → ℂ)
    (a : Fin (d+1)) (g : Fin d) : ℝ :=
  ‖∑ i, conj ((U a : Matrix (Fin d) (Fin d) ℂ) i g) * x i‖ ^ 2

theorem ov_nonneg (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d → ℂ)
    (a : Fin (d+1)) (g : Fin d) : 0 ≤ ov U x a g := by
  rw [ov]; positivity

/-- `M_β` is positive semidefinite. -/
theorem Mb_posSemidef (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ)
    (hw : ∀ a alpha, 0 ≤ (tau s eta a alpha).trace.re) (beta : Fin s.beta) :
    (Mb U s eta beta).PosSemidef := by
  classical
  rw [Mb]
  refine Matrix.nonneg_iff_posSemidef.mp
    (Finset.sum_nonneg (fun a _ => Finset.sum_nonneg (fun alpha _ => ?_)))
  exact Matrix.nonneg_iff_posSemidef.mpr
    (OpNormTK.posSemidef_real_smul _ (hw a alpha) _ (proj_posSemidef (U a) _))

/-- The quadratic form of `M_β` is the weighted sum of squared overlaps. -/
theorem Mb_quadForm (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (beta : Fin s.beta) (x : Fin d → ℂ) :
    (star x ⬝ᵥ (Mb U s eta beta *ᵥ x)).re
      = ∑ a, ∑ alpha, (tau s eta a alpha).trace.re * ov U x a (s.output alpha beta) := by
  classical
  have hterm : ∀ (a : Fin (d+1)) (alpha : Fin s.alpha),
      star x ⬝ᵥ ((((((tau s eta a alpha).trace.re : ℝ) : ℂ)
          • proj (U a) (s.output alpha beta)) *ᵥ x))
        = (((tau s eta a alpha).trace.re * ov U x a (s.output alpha beta) : ℝ) : ℂ) := by
    intro a alpha
    rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, quadForm_proj, ov]
    push_cast
    ring
  rw [Mb, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl (fun alpha _ => ?_)
  rw [hterm a alpha, Complex.ofReal_re]

/-- Columns of a unitary matrix are unit vectors. -/
theorem unitary_col_normSq (U : Matrix.unitaryGroup (Fin d) ℂ) (g : Fin d) :
    ∑ i, ‖(U : Matrix (Fin d) (Fin d) ℂ) i g‖ ^ 2 = 1 := by
  classical
  have h : ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) g g
      = (1 : Matrix (Fin d) (Fin d) ℂ) g g := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self]
  rw [Matrix.mul_apply, Matrix.one_apply_eq] at h
  have h2 : ((∑ i, ‖(U : Matrix (Fin d) (Fin d) ℂ) i g‖ ^ 2 : ℝ) : ℂ) = 1 := by
    rw [Complex.ofReal_sum, ← h]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    simp only [Matrix.conjTranspose_apply, RCLike.star_def]
    push_cast
    exact (RCLike.conj_mul _).symm
  exact_mod_cast h2

/-- Mutual unbiasedness, written as an overlap of columns. -/
theorem mub_overlap_norm {U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ} (hU : IsMUB d U)
    (a b : Fin (d+1)) (hab : a ≠ b) (g h : Fin d) :
    ‖∑ i, conj ((U a : Matrix (Fin d) (Fin d) ℂ) i g)
        * (U b : Matrix (Fin d) (Fin d) ℂ) i h‖ = 1 / Real.sqrt (d : ℝ) := by
  classical
  have hsum : (∑ i, conj ((U a : Matrix (Fin d) (Fin d) ℂ) i g)
      * (U b : Matrix (Fin d) (Fin d) ℂ) i h)
      = ((U a : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U b : Matrix (Fin d) (Fin d) ℂ)) g h := by
    rw [Matrix.mul_apply]
    exact Finset.sum_congr rfl (fun i _ => by
      simp [Matrix.conjTranspose_apply, RCLike.star_def])
  rw [hsum]
  have hns := hU a b hab g h
  rw [Complex.normSq_eq_norm_sq] at hns
  have hnn : (0 : ℝ) ≤ ‖((U a : Matrix (Fin d) (Fin d) ℂ)ᴴ
      * (U b : Matrix (Fin d) (Fin d) ℂ)) g h‖ := norm_nonneg _
  rw [← Real.sqrt_sq hnn, hns, one_div, Real.sqrt_inv, ← one_div]

/-- **Step 5.**  The operator norm of `M_β`. -/
theorem Mb_opNorm_le {d l r : ℕ} (hd : 0 < d)
    (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ) (hU : IsMUB d U)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (heta : IsDensityMatrix eta)
    (hw : ∀ a alpha, 0 ≤ (tau s eta a alpha).trace.re) (beta : Fin s.beta) :
    ‖Mb U s eta beta‖ ≤ 1 + (d : ℝ) / Real.sqrt (d : ℝ) := by
  classical
  have hs : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  refine OpNormTK.l2_opNorm_le_of_quadForm _ (Mb_posSemidef U s eta hw beta) _
    (by positivity) (fun x => ?_)
  rw [Mb_quadForm]
  -- pick a maximising column in each basis
  have hex : ∀ a : Fin (d+1), ∃ g : Fin d, ∀ g' : Fin d, ov U x a g' ≤ ov U x a g := by
    intro a
    obtain ⟨g, -, hg⟩ := Finset.exists_max_image (Finset.univ : Finset (Fin d)) (ov U x a)
      ⟨⟨0, hd⟩, Finset.mem_univ _⟩
    exact ⟨g, fun g' => hg g' (Finset.mem_univ _)⟩
  choose g hg using hex
  -- Alice's weights sum to one at each basis label
  have hwt : ∀ a : Fin (d+1), ∑ alpha, (tau s eta a alpha).trace.re = 1 := by
    intro a
    have h := congrArg Complex.re (tau_sum_trace s eta a)
    rw [Complex.re_sum, heta.2] at h
    simpa using h
  have hrow : ∀ a : Fin (d+1),
      (∑ alpha, (tau s eta a alpha).trace.re * ov U x a (s.output alpha beta))
        ≤ ov U x a (g a) := by
    intro a
    calc ∑ alpha, (tau s eta a alpha).trace.re * ov U x a (s.output alpha beta)
        ≤ ∑ alpha, (tau s eta a alpha).trace.re * ov U x a (g a) :=
          Finset.sum_le_sum (fun alpha _ =>
            mul_le_mul_of_nonneg_left (hg a _) (hw a alpha))
      _ = (∑ alpha, (tau s eta a alpha).trace.re) * ov U x a (g a) := by rw [Finset.sum_mul]
      _ = ov U x a (g a) := by rw [hwt a, one_mul]
  have : Nonempty (Fin (d+1)) := ⟨⟨0, Nat.succ_pos d⟩⟩
  have hov : ∑ a, ov U x a (g a)
      ≤ (1 + (1 / Real.sqrt (d:ℝ)) * (((d:ℝ) + 1) - 1)) * ∑ i, ‖x i‖ ^ 2 := by
    have h := OpNormTK.sum_sq_overlap_le_pi
      (ι := Fin (d+1)) (m := Fin d)
      (fun a i => (U a : Matrix (Fin d) (Fin d) ℂ) i (g a)) x (1 / Real.sqrt (d:ℝ))
      (by positivity)
      (fun a => unitary_col_normSq (U a) (g a))
      (fun a b hab => le_of_eq (mub_overlap_norm hU a b hab (g a) (g b)))
    simpa [ov, Fintype.card_fin] using h
  calc (∑ a, ∑ alpha, (tau s eta a alpha).trace.re * ov U x a (s.output alpha beta))
      ≤ ∑ a, ov U x a (g a) := Finset.sum_le_sum (fun a _ => hrow a)
    _ ≤ (1 + (1 / Real.sqrt (d:ℝ)) * (((d:ℝ) + 1) - 1)) * ∑ i, ‖x i‖ ^ 2 := hov
    _ = (1 + (d : ℝ) / Real.sqrt (d : ℝ)) * ∑ i, ‖x i‖ ^ 2 := by
        rw [show ((d:ℝ) + 1) - 1 = (d:ℝ) from by ring, one_div, inv_mul_eq_div]

/-- **Step 5 in the paper's stated form.**  The sharper constant `1 + d/√d` proved above
dominates the paper's `(d+2)/√d + 1`. -/
theorem Mb_opNorm_le_paper {d l r : ℕ} (hd : 0 < d)
    (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ) (hU : IsMUB d U)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (heta : IsDensityMatrix eta)
    (hw : ∀ a alpha, 0 ≤ (tau s eta a alpha).trace.re) (beta : Fin s.beta) :
    ‖Mb U s eta beta‖ ≤ ((d : ℝ) + 2) / Real.sqrt (d : ℝ) + 1 := by
  refine le_trans (Mb_opNorm_le hd U hU s eta heta hw beta) ?_
  have hs : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr (by exact_mod_cast hd)
  have h : (d : ℝ) / Real.sqrt (d : ℝ) ≤ ((d : ℝ) + 2) / Real.sqrt (d : ℝ) := by
    gcongr
    linarith
  linarith

/-- **Theorem IV.1 (Beigi-Konig, arXiv:1101.1065v3, PDF p.10).**  Any instantaneous
measurement identifies a mutually unbiased basis state with success weight at most
`2r/√d`.  Unconditional: every step of the paper's argument is discharged. -/
theorem instantaneous_identification_bound_full {d l r : ℕ} (hd : 0 < d)
    (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ) (hU : IsMUB d U)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (heta : IsDensityMatrix eta) :
    mubSuccess U s eta ≤ 2 * (r : ℝ) / Real.sqrt (d : ℝ) := by
  have hw : ∀ (a : Fin (d+1)) (alpha : Fin s.alpha), 0 ≤ (tau s eta a alpha).trace.re := by
    intro a alpha
    have h := (tau_posSemidef s eta heta.1 a alpha).trace_nonneg
    simpa using (Complex.le_def.mp h).1
  exact instantaneous_identification_bound_of_step5 hd U s eta heta.1
    (fun beta => Mb_opNorm_le_paper hd U hU s eta heta hw beta)

end IV1


namespace TN

open scoped Matrix ComplexOrder MatrixOrder NNReal ComplexConjugate
open QAlgorithms

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- `cfc Real.sqrt` and Mathlib's `CFC.sqrt` agree on positive matrices. -/
theorem cfc_sqrt_eq_CFC_sqrt (X : Matrix ι ι ℂ) (hX : (0 : Matrix ι ι ℂ) ≤ X) :
    cfc Real.sqrt X = CFC.sqrt X := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real NNReal.sqrt X hX]
  refine cfc_congr ?_
  intro x hx
  have hx0 : 0 ≤ x := spectrum_nonneg_of_nonneg hX hx
  simp only []
  rw [Real.coe_sqrt, Real.coe_toNNReal x hx0]

/-- The library's trace norm and `WildeQIT`'s are the same function. -/
theorem traceNorm_eq_wilde (M : Matrix ι ι ℂ) :
    QAlgorithms.traceNorm M = WildeQIT.traceNorm M := by
  rw [QAlgorithms.traceNorm, WildeQIT.traceNorm,
    cfc_sqrt_eq_CFC_sqrt _ (Matrix.posSemidef_conjTranspose_mul_self M).nonneg]

/-- **Contraction bound**, transported to `QAlgorithms.traceNorm`. -/
theorem norm_trace_mul_le (X A : Matrix ι ι ℂ) (h : Aᴴ * A ≤ 1) :
    ‖(X * A).trace‖ ≤ QAlgorithms.traceNorm X := by
  rw [traceNorm_eq_wilde]
  exact (BenyOreshkov.AQEC.traceNorm_dual X).2 A h

/-- **The maximising unitary**, transported to `QAlgorithms.traceNorm`. -/
theorem exists_unitary_eq_traceNorm (X : Matrix ι ι ℂ) :
    ∃ U ∈ Matrix.unitaryGroup ι ℂ, QAlgorithms.traceNorm X = ‖(X * U).trace‖ := by
  rw [traceNorm_eq_wilde]
  exact (BenyOreshkov.AQEC.traceNorm_dual X).1.1

/-- Every entry of a unitary matrix has modulus at most one. -/
theorem norm_entry_unitary_le_one {U : Matrix ι ι ℂ} (hU : U ∈ Matrix.unitaryGroup ι ℂ)
    (i j : ι) : ‖U i j‖ ≤ 1 := by
  classical
  have hstar : star U * U = 1 := hU.1
  have h : ∑ k, ‖U k j‖ ^ 2 = 1 := by
    have hcol : ((Uᴴ * U) j j) = (1 : Matrix ι ι ℂ) j j := by
      rw [← Matrix.star_eq_conjTranspose, hstar]
    rw [Matrix.mul_apply, Matrix.one_apply_eq] at hcol
    have h2 : ((∑ k, ‖U k j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_sum, ← hcol]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      simp only [Matrix.conjTranspose_apply, RCLike.star_def]
      push_cast
      exact (RCLike.conj_mul _).symm
    exact_mod_cast h2
  have hle : ‖U i j‖ ^ 2 ≤ 1 := by
    rw [← h]
    exact Finset.single_le_sum (f := fun k => ‖U k j‖ ^ 2)
      (fun k _ => sq_nonneg _) (Finset.mem_univ i)
  nlinarith [norm_nonneg (U i j), hle]

/-- The trace norm is at most the sum of the moduli of all entries. -/
theorem traceNorm_le_sum_abs (X : Matrix ι ι ℂ) :
    QAlgorithms.traceNorm X ≤ ∑ p, ∑ q, ‖X p q‖ := by
  classical
  obtain ⟨U, hU, hXU⟩ := exists_unitary_eq_traceNorm X
  rw [hXU]
  have hexp : (X * U).trace = ∑ p, ∑ q, X p q * U q p := by
    rw [Matrix.trace]
    exact Finset.sum_congr rfl (fun p _ => by rw [Matrix.diag_apply, Matrix.mul_apply])
  rw [hexp]
  calc ‖∑ p, ∑ q, X p q * U q p‖ ≤ ∑ p, ‖∑ q, X p q * U q p‖ := norm_sum_le _ _
    _ ≤ ∑ p, ∑ q, ‖X p q * U q p‖ := Finset.sum_le_sum (fun p _ => norm_sum_le _ _)
    _ ≤ ∑ p, ∑ q, ‖X p q‖ := by
        refine Finset.sum_le_sum (fun p _ => Finset.sum_le_sum (fun q _ => ?_))
        rw [norm_mul]
        calc ‖X p q‖ * ‖U q p‖ ≤ ‖X p q‖ * 1 :=
              mul_le_mul_of_nonneg_left (norm_entry_unitary_le_one hU q p) (norm_nonneg _)
          _ = ‖X p q‖ := mul_one _

/-- Every entry is bounded by the trace norm. -/
theorem norm_entry_le_traceNorm (X : Matrix ι ι ℂ) (p q : ι) :
    ‖X p q‖ ≤ QAlgorithms.traceNorm X := by
  classical
  have hcj : (Matrix.single q p (1 : ℂ))ᴴ = Matrix.single p q (1 : ℂ) := by
    ext i j
    rw [Matrix.conjTranspose_apply]
    by_cases h : p = i ∧ q = j
    · obtain ⟨rfl, rfl⟩ := h
      rw [Matrix.single_apply_same, Matrix.single_apply_same, star_one]
    · rw [Matrix.single_apply_of_ne (h := fun hc => h ⟨hc.2, hc.1⟩),
        Matrix.single_apply_of_ne (h := h), star_zero]
  have hA : (Matrix.single q p (1 : ℂ))ᴴ * Matrix.single q p (1 : ℂ) ≤ 1 := by
    rw [hcj, Matrix.single_mul_single_same, one_mul]
    refine sub_nonneg.mp (Matrix.nonneg_iff_posSemidef.mpr ?_)
    have h1 : (1 : Matrix ι ι ℂ) - Matrix.single p p (1 : ℂ)
        = Matrix.diagonal (fun i => if i = p then (0 : ℂ) else 1) := by
      ext i j
      rw [Matrix.sub_apply, Matrix.one_apply, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij
        by_cases hp : i = p
        · subst hp; rw [Matrix.single_apply_same]; simp
        · rw [Matrix.single_apply_of_ne (h := fun hc => hp hc.1.symm)]; simp [hp]
      · rw [Matrix.single_apply_of_ne (h := fun hc => hij (hc.1.symm.trans hc.2))]
        simp [hij]
    rw [h1]
    refine (Matrix.posSemidef_diagonal_iff).mpr (fun i => ?_)
    by_cases hp : i = p <;> simp [hp]
  have h := norm_trace_mul_le X (Matrix.single q p (1 : ℂ)) hA
  have hdiag : ∀ b : ι, (X * Matrix.single q p (1 : ℂ)) b b
      = if b = p then X p q else 0 := by
    intro b
    rw [Matrix.mul_apply]
    by_cases hb : b = p
    · subst hb
      rw [if_pos rfl, Finset.sum_eq_single q]
      · rw [Matrix.single_apply_same, mul_one]
      · intro c _ hc
        rw [Matrix.single_apply_of_ne (h := fun hx => hc hx.1.symm), mul_zero]
      · intro hq; exact absurd (Finset.mem_univ q) hq
    · rw [if_neg hb, Finset.sum_eq_zero]
      intro c _
      rw [Matrix.single_apply_of_ne (h := fun hx => hb hx.2.symm), mul_zero]
  have heq : (X * Matrix.single q p (1 : ℂ)).trace = X p q := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, hdiag]
    simp
  rwa [heq] at h

/-- **Lower bound for a diagonal matrix**: its trace norm is at least (in fact equals)
the sum of the moduli of the diagonal entries.  The maximising unitary is the diagonal
matrix of phases. -/
theorem sum_abs_diag_le_traceNorm (f : ι → ℂ) :
    ∑ i, ‖f i‖ ≤ QAlgorithms.traceNorm (Matrix.diagonal f) := by
  classical
  set u : ι → ℂ := fun i => if f i = 0 then 1 else (starRingEnd ℂ) (f i) / (‖f i‖ : ℂ) with hu
  have hnorm : ∀ i, ‖u i‖ = 1 := by
    intro i
    by_cases h : f i = 0 <;> simp [hu, h, norm_div]
  have hfu : ∀ i, f i * u i = ((‖f i‖ : ℝ) : ℂ) := by
    intro i
    by_cases h : f i = 0
    · simp [hu, h]
    · have hne : (‖f i‖ : ℂ) ≠ 0 := by
        simpa using (norm_ne_zero_iff.mpr h)
      rw [hu]
      simp only [if_neg h]
      field_simp
      rw [mul_comm]
      exact RCLike.conj_mul (f i)
  have hUU : (Matrix.diagonal u)ᴴ * Matrix.diagonal u = 1 := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    rw [show (1 : Matrix ι ι ℂ) = Matrix.diagonal (fun _ => (1 : ℂ)) from
      (Matrix.diagonal_one).symm]
    congr 1
    funext i
    have := RCLike.conj_mul (u i)
    simp only [Pi.star_apply, RCLike.star_def, Pi.mul_apply]
    rw [this, hnorm i]
    norm_num
  have htr : (Matrix.diagonal f * Matrix.diagonal u).trace = ((∑ i, ‖f i‖ : ℝ) : ℂ) := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal, Complex.ofReal_sum]
    exact Finset.sum_congr rfl (fun i _ => hfu i)
  have h := norm_trace_mul_le (Matrix.diagonal f) (Matrix.diagonal u) (le_of_eq hUU)
  rw [htr] at h
  have hnn : (0 : ℝ) ≤ ∑ i, ‖f i‖ := Finset.sum_nonneg (fun i _ => norm_nonneg _)
  rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn] at h
  exact h

/-- For a positive semidefinite `A`, `cfc Real.sqrt (Aᴴ * A) = A`. -/
theorem cfc_sqrt_conjTranspose_mul_self {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    cfc Real.sqrt (Aᴴ * A) = A := by
  have hherm : Aᴴ = A := hA.isHermitian.eq
  have hle : (0 : Matrix ι ι ℂ) ≤ A := hA.nonneg
  have hsq : (0 : Matrix ι ι ℂ) ≤ A ^ 2 := (hA.pow 2).nonneg
  rw [hherm, ← sq, cfc_sqrt_eq_CFC_sqrt _ hsq, CFC.sqrt_sq A hle]

/-- On positive semidefinite matrices the trace norm is the trace. -/
theorem traceNorm_of_posSemidef {A : Matrix ι ι ℂ} (hA : A.PosSemidef) :
    QAlgorithms.traceNorm A = A.trace.re := by
  rw [QAlgorithms.traceNorm, cfc_sqrt_conjTranspose_mul_self hA]

/-- A density matrix has trace norm one. -/
theorem traceNorm_of_isDensityMatrix {rho : Matrix ι ι ℂ} (hrho : IsDensityMatrix rho) :
    QAlgorithms.traceNorm rho = 1 := by
  rw [traceNorm_of_posSemidef hrho.1, hrho.2]
  norm_num

/-- The trace norm is nonnegative, with no hypothesis on the matrix. -/
theorem traceNorm_nonneg (A : Matrix ι ι ℂ) : 0 ≤ QAlgorithms.traceNorm A := by
  have hAA : (0 : Matrix ι ι ℂ) ≤ Aᴴ * A := (Matrix.posSemidef_conjTranspose_mul_self A).nonneg
  have hpos : (0 : Matrix ι ι ℂ) ≤ cfc Real.sqrt (Aᴴ * A) := by
    rw [cfc_sqrt_eq_CFC_sqrt _ hAA]
    exact CFC.sqrt_nonneg _
  have h := (Matrix.nonneg_iff_posSemidef.mp hpos).trace_nonneg
  exact (RCLike.nonneg_iff.mp h).1

/-- Every entry of a density matrix has modulus at most one. -/
theorem norm_entry_isDensityMatrix_le_one {rho : Matrix ι ι ℂ} (hrho : IsDensityMatrix rho)
    (p q : ι) : ‖rho p q‖ ≤ 1 := by
  have h := norm_entry_le_traceNorm rho p q
  rwa [traceNorm_of_isDensityMatrix hrho] at h

end TN

namespace DM

open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate
open QAlgorithms
open QAlgorithms.Papers.Independent.Information100.P34 (diamondDistance)

/-- The sum of the moduli of all entries of a matrix. -/
def entrySum {m : Type} [Fintype m] (M : Matrix m m ℂ) : ℝ := ∑ i, ∑ j, ‖M i j‖

theorem entrySum_nonneg {m : Type} [Fintype m] (M : Matrix m m ℂ) : 0 ≤ entrySum M :=
  Finset.sum_nonneg (fun i _ => Finset.sum_nonneg (fun j _ => norm_nonneg _))

/-- If every entry of `B` has modulus at most one, `|Tr(E B)|` is at most the entry sum of `E`. -/
theorem norm_trace_mul_le_entrySum {m : Type} [Fintype m] [DecidableEq m]
    (E B : Matrix m m ℂ) (hB : ∀ i j, ‖B i j‖ ≤ 1) :
    ‖(E * B).trace‖ ≤ entrySum E := by
  classical
  have hexp : (E * B).trace = ∑ i, ∑ j, E i j * B j i := by
    rw [Matrix.trace]
    exact Finset.sum_congr rfl (fun i _ => by rw [Matrix.diag_apply, Matrix.mul_apply])
  rw [hexp, entrySum]
  calc ‖∑ i, ∑ j, E i j * B j i‖ ≤ ∑ i, ‖∑ j, E i j * B j i‖ := norm_sum_le _ _
    _ ≤ ∑ i, ∑ j, ‖E i j * B j i‖ := Finset.sum_le_sum (fun i _ => norm_sum_le _ _)
    _ ≤ ∑ i, ∑ j, ‖E i j‖ := by
        refine Finset.sum_le_sum (fun i _ => Finset.sum_le_sum (fun j _ => ?_))
        rw [norm_mul]
        calc ‖E i j‖ * ‖B j i‖ ≤ ‖E i j‖ * 1 :=
              mul_le_mul_of_nonneg_left (hB j i) (norm_nonneg _)
          _ = ‖E i j‖ := mul_one _

/-- A uniform entry bound gives a crude trace-norm bound.  Only boundedness is wanted. -/
theorem traceNorm_le_card_sq_mul {m : Type} [Fintype m] [DecidableEq m]
    (M : Matrix m m ℂ) (T : ℝ) (h : ∀ i j, ‖M i j‖ ≤ T) :
    QAlgorithms.traceNorm M ≤ (Fintype.card m : ℝ) ^ 2 * T := by
  classical
  refine le_trans (TN.traceNorm_le_sum_abs M) ?_
  calc ∑ i, ∑ j, ‖M i j‖ ≤ ∑ _i : m, (Fintype.card m : ℝ) * T := by
        refine Finset.sum_le_sum (fun i _ => ?_)
        calc ∑ j, ‖M i j‖ ≤ ∑ _j : m, T := Finset.sum_le_sum (fun j _ => h i j)
          _ = (Fintype.card m : ℝ) * T := by
              rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (Fintype.card m : ℝ) ^ 2 * T := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc, sq]

/-- A nonnegative real multiple of a positive semidefinite matrix is positive semidefinite. -/
theorem posSemidef_real_smul' {m : Type} [Fintype m] (c : ℝ) (hc : 0 ≤ c) (P : Matrix m m ℂ)
    (hP : P.PosSemidef) : (((c : ℝ) : ℂ) • P).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ (fun x => ?_)
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hP.1.eq]
    simp [RCLike.star_def]
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul]
    exact mul_nonneg (Complex.zero_le_real.mpr hc) (hP.dotProduct_mulVec_nonneg x)

/-- **The diamond-distance lower bound.**  Any density matrix on the doubled input space
witnesses a lower bound, provided the defining set is bounded above. -/
theorem le_diamondDistance {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (E N : Superop A B) (K : ℝ)
    (hK : ∀ sigma : Matrix (A × A) (A × A) ℂ, IsDensityMatrix sigma →
      QAlgorithms.traceNorm (idTensorSuperop (R := A) E sigma
        - idTensorSuperop (R := A) N sigma) / 2 ≤ K)
    (rho : Matrix (A × A) (A × A) ℂ) (hrho : IsDensityMatrix rho) :
    QAlgorithms.traceNorm (idTensorSuperop (R := A) E rho
        - idTensorSuperop (R := A) N rho) / 2 ≤ diamondDistance E N := by
  rw [diamondDistance]
  refine le_csSup ⟨K, ?_⟩ ⟨rho, hrho, rfl⟩
  rintro v ⟨sigma, hsigma, rfl⟩
  exact hK sigma hsigma

end DM

namespace COR2

open scoped Matrix ComplexOrder MatrixOrder ComplexConjugate Kronecker
open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P57
open QAlgorithms.Papers.Independent.Information100.P34 (diamondDistance)

/-- The classical-output channel of a family of effects. -/
def measChannel {A B : Type} [Fintype A] [DecidableEq B] (E : B → Matrix A A ℂ) :
    Superop A B :=
  fun X => Matrix.diagonal fun x => (E x * X).trace

/-- A rank-one diagonal projector on the reference system. -/
def pr {A : Type} [DecidableEq A] (a0 : A) : Matrix A A ℂ :=
  Matrix.diagonal fun i => if i = a0 then (1 : ℂ) else 0

theorem measChannel_smul {A B : Type} [Fintype A] [DecidableEq B] (E : B → Matrix A A ℂ)
    (c : ℂ) (X : Matrix A A ℂ) : measChannel E (c • X) = c • measChannel E X := by
  rw [measChannel, measChannel, ← Matrix.diagonal_smul]
  congr 1
  funext x
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Pi.smul_apply, smul_eq_mul]

/-- `id ⊗ measChannel` on a product input with diagonal reference factor. -/
theorem idTensor_measChannel_diagonal {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (E : B → Matrix A A ℂ) (pf : A → ℂ) (sigma : Matrix A A ℂ) :
    idTensorSuperop (R := A) (measChannel E) (Matrix.diagonal pf ⊗ₖ sigma)
      = Matrix.diagonal pf ⊗ₖ measChannel E sigma := by
  classical
  ext P Q
  have hblk : (Matrix.of fun i j => (Matrix.diagonal pf ⊗ₖ sigma) (P.1, i) (Q.1, j))
      = (Matrix.diagonal pf P.1 Q.1) • sigma := by
    ext i j
    simp [Matrix.kroneckerMap_apply, Matrix.smul_apply, smul_eq_mul]
  rw [idTensorSuperop, Matrix.of_apply, hblk, measChannel_smul, Matrix.smul_apply,
    smul_eq_mul, Matrix.kroneckerMap_apply]

/-- **The key lower bound**: feeding a product state through both channels. -/
theorem sum_abs_le_traceNorm_product {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (E O : B → Matrix A A ℂ) (a0 : A) (sigma : Matrix A A ℂ) :
    ∑ x : B, ‖(E x * sigma).trace - (O x * sigma).trace‖
      ≤ QAlgorithms.traceNorm
          (idTensorSuperop (R := A) (measChannel E) (pr a0 ⊗ₖ sigma)
            - idTensorSuperop (R := A) (measChannel O) (pr a0 ⊗ₖ sigma)) := by
  classical
  rw [pr, idTensor_measChannel_diagonal, idTensor_measChannel_diagonal]
  have hsub : Matrix.diagonal (fun i => if i = a0 then (1 : ℂ) else 0) ⊗ₖ measChannel E sigma
      - Matrix.diagonal (fun i => if i = a0 then (1 : ℂ) else 0) ⊗ₖ measChannel O sigma
      = Matrix.diagonal (fun i => if i = a0 then (1 : ℂ) else 0)
          ⊗ₖ Matrix.diagonal (fun x => (E x * sigma).trace - (O x * sigma).trace) := by
    ext P Q
    simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply, measChannel, Matrix.diagonal]
    by_cases h : P.2 = Q.2 <;> simp [h, mul_sub]
  rw [hsub, Matrix.diagonal_kronecker_diagonal]
  refine le_trans (le_of_eq ?_) (TN.sum_abs_diag_le_traceNorm _)
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_eq_single a0]
  · simp
  · intro b _ hb; simp [hb]
  · intro hc; exact absurd (Finset.mem_univ a0) hc

theorem pr_posSemidef {A : Type} [Fintype A] [DecidableEq A] (a0 : A) :
    (pr a0).PosSemidef := by
  refine Matrix.posSemidef_diagonal_iff.mpr (fun i => ?_)
  by_cases h : i = a0 <;> simp [h]

theorem pr_trace {A : Type} [Fintype A] [DecidableEq A] (a0 : A) :
    (pr a0).trace = 1 := by
  classical
  rw [pr, Matrix.trace_diagonal]
  simp

theorem isDensityMatrix_pr_kronecker {A : Type} [Fintype A] [DecidableEq A] (a0 : A)
    {sigma : Matrix A A ℂ} (hs : IsDensityMatrix sigma) :
    IsDensityMatrix (pr a0 ⊗ₖ sigma) := by
  refine ⟨(pr_posSemidef a0).kronecker hs.1, ?_⟩
  rw [Matrix.trace_kronecker, pr_trace, hs.2, one_mul]

/-- A uniform bound on the trace norm of the channel difference, valid for every input
density matrix.  Only existence of some bound matters: this is what makes the supremum
in `diamondDistance` an honest supremum. -/
theorem traceNorm_idTensor_measChannel_diff_le {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (E O : B → Matrix A A ℂ)
    (rho : Matrix (A × A) (A × A) ℂ) (hrho : IsDensityMatrix rho) :
    QAlgorithms.traceNorm (idTensorSuperop (R := A) (measChannel E) rho
        - idTensorSuperop (R := A) (measChannel O) rho) / 2
      ≤ (Fintype.card (A × B) : ℝ) ^ 2 * ∑ x : B, (DM.entrySum (E x) + DM.entrySum (O x)) := by
  classical
  set T : ℝ := ∑ x : B, (DM.entrySum (E x) + DM.entrySum (O x)) with hT
  have hT0 : 0 ≤ T :=
    Finset.sum_nonneg (fun x _ => by
      have := DM.entrySum_nonneg (E x); have := DM.entrySum_nonneg (O x); linarith)
  have hentry : ∀ P Q : A × B,
      ‖(idTensorSuperop (R := A) (measChannel E) rho
        - idTensorSuperop (R := A) (measChannel O) rho) P Q‖ ≤ T := by
    intro P Q
    have hB : ∀ i j, ‖(Matrix.of fun i j => rho (P.1, i) (Q.1, j) : Matrix A A ℂ) i j‖ ≤ 1 :=
      fun i j => TN.norm_entry_isDensityMatrix_le_one hrho _ _
    have hle : DM.entrySum (E P.2) + DM.entrySum (O P.2) ≤ T := by
      rw [hT]
      refine Finset.single_le_sum (f := fun x => DM.entrySum (E x) + DM.entrySum (O x))
        (fun x _ => by
          have := DM.entrySum_nonneg (E x); have := DM.entrySum_nonneg (O x); linarith)
        (Finset.mem_univ P.2)
    rw [Matrix.sub_apply, idTensorSuperop, idTensorSuperop, Matrix.of_apply, Matrix.of_apply,
      measChannel, measChannel, Matrix.diagonal_apply, Matrix.diagonal_apply]
    by_cases h : P.2 = Q.2
    · rw [if_pos h, if_pos h]
      refine le_trans (norm_sub_le _ _) (le_trans (add_le_add ?_ ?_) hle)
      · exact DM.norm_trace_mul_le_entrySum _ _ hB
      · exact DM.norm_trace_mul_le_entrySum _ _ hB
    · rw [if_neg h, if_neg h]
      simpa using hT0
  have hmain := DM.traceNorm_le_card_sq_mul _ T hentry
  have hnn := TN.traceNorm_nonneg (idTensorSuperop (R := A) (measChannel E) rho
    - idTensorSuperop (R := A) (measChannel O) rho)
  linarith

theorem sum_swap21 {M : Type} [AddCommMonoid M] {A1 A2 B1 : Type}
    [Fintype A1] [Fintype A2] [Fintype B1] (F : A1 → A2 → B1 → M) :
    (∑ a1, ∑ a2, ∑ b1, F a1 a2 b1) = ∑ b1, ∑ a1, ∑ a2, F a1 a2 b1 := by
  classical
  have hL : (∑ a1, ∑ a2, ∑ b1, F a1 a2 b1)
      = ∑ p : A1 × A2, ∑ b1, F p.1 p.2 b1 := by simp [Fintype.sum_prod_type]
  have hR : (∑ b1, ∑ a1, ∑ a2, F a1 a2 b1)
      = ∑ b1, ∑ p : A1 × A2, F p.1 p.2 b1 := by simp [Fintype.sum_prod_type]
  rw [hL, hR, Finset.sum_comm]

theorem sum_swap22 {M : Type} [AddCommMonoid M] {A1 A2 B1 B2 : Type}
    [Fintype A1] [Fintype A2] [Fintype B1] [Fintype B2] (F : A1 → A2 → B1 → B2 → M) :
    (∑ a1, ∑ a2, ∑ b1, ∑ b2, F a1 a2 b1 b2)
      = ∑ b1, ∑ b2, ∑ a1, ∑ a2, F a1 a2 b1 b2 := by
  classical
  have hL : (∑ a1, ∑ a2, ∑ b1, ∑ b2, F a1 a2 b1 b2)
      = ∑ p : A1 × A2, ∑ q : B1 × B2, F p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
  have hR : (∑ b1, ∑ b2, ∑ a1, ∑ a2, F a1 a2 b1 b2)
      = ∑ q : B1 × B2, ∑ p : A1 × A2, F p.1 p.2 q.1 q.2 := by simp [Fintype.sum_prod_type]
  rw [hL, hR, Finset.sum_comm]

/-- **The instantaneous effects form a complete POVM.**  Needs only `tr eta = 1`. -/
theorem sum_instantEffect {d l r : ℕ} (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (htr : eta.trace = 1) :
    ∑ x : Fin d, instantEffect s eta x = 1 := by
  classical
  ext p q
  rw [Matrix.sum_apply]
  -- 1. push the outcome sum inside and collapse the guard
  have h1 : (∑ x : Fin d, instantEffect s eta x p q)
      = ∑ alpha, ∑ beta, ∑ u : Fin l × Fin r, ∑ v : Fin l × Fin r,
          eta v u * s.alice alpha (p.1, u.1) (q.1, v.1) * s.bob beta (p.2, u.2) (q.2, v.2) := by
    have hbody : ∀ x : Fin d, instantEffect s eta x p q
        = ∑ alpha, ∑ beta, if s.output alpha beta = x then
            (∑ u : Fin l × Fin r, ∑ v : Fin l × Fin r,
              eta v u * s.alice alpha (p.1, u.1) (q.1, v.1) *
                s.bob beta (p.2, u.2) (q.2, v.2)) else 0 := fun x => rfl
    rw [Finset.sum_congr rfl (fun x _ => hbody x)]
    rw [(sum_swap21 (fun (alpha : Fin s.alpha) (beta : Fin s.beta) (x : Fin d) =>
      if s.output alpha beta = x then
        (∑ u : Fin l × Fin r, ∑ v : Fin l × Fin r,
          eta v u * s.alice alpha (p.1, u.1) (q.1, v.1) *
            s.bob beta (p.2, u.2) (q.2, v.2)) else 0)).symm]
    refine Finset.sum_congr rfl (fun alpha _ => Finset.sum_congr rfl (fun beta _ => ?_))
    simp
  -- 2. move the POVM sums inside
  have h2 : ∀ u v : Fin l × Fin r,
      (∑ alpha, ∑ beta, eta v u * s.alice alpha (p.1, u.1) (q.1, v.1)
          * s.bob beta (p.2, u.2) (q.2, v.2))
        = eta v u * (1 : Matrix (Fin (d+1) × Fin l) (Fin (d+1) × Fin l) ℂ)
              (p.1, u.1) (q.1, v.1)
            * (1 : Matrix (Fin d × Fin r) (Fin d × Fin r) ℂ) (p.2, u.2) (q.2, v.2) := by
    intro u v
    rw [← Finset.sum_mul_sum, ← Finset.mul_sum, ← Matrix.sum_apply, ← Matrix.sum_apply,
      s.alice_povm.2, s.bob_povm.2]
  rw [h1, sum_swap22, Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => h2 u v))]
  -- 3. the two identity factors force p = q and u = v
  simp only [Matrix.one_apply, Prod.mk.injEq]
  by_cases hpq : p = q
  · subst hpq
    have hcol : ∀ u : Fin l × Fin r,
        (∑ v : Fin l × Fin r, eta v u * (if p.1 = p.1 ∧ u.1 = v.1 then (1:ℂ) else 0)
            * (if p.2 = p.2 ∧ u.2 = v.2 then (1:ℂ) else 0)) = eta u u := by
      intro u
      rw [Finset.sum_eq_single u]
      · simp
      · intro b _ hb
        by_cases hb1 : u.1 = b.1
        · have hb2 : ¬ u.2 = b.2 := fun hx => hb (Prod.ext_iff.mpr ⟨hb1, hx⟩).symm
          simp [hb2]
        · simp [hb1]
      · intro hc; exact absurd (Finset.mem_univ u) hc
    rw [Finset.sum_congr rfl (fun u _ => hcol u),
      show (∑ u : Fin l × Fin r, eta u u) = eta.trace from rfl, htr, if_pos rfl]
  · have hzero : ∀ u v : Fin l × Fin r,
        eta v u * (if p.1 = q.1 ∧ u.1 = v.1 then (1:ℂ) else 0)
          * (if p.2 = q.2 ∧ u.2 = v.2 then (1:ℂ) else 0) = 0 := by
      intro u v
      by_cases hp1 : p.1 = q.1
      · have hp2 : ¬ p.2 = q.2 := fun hx => hpq (Prod.ext_iff.mpr ⟨hp1, hx⟩)
        simp [hp2]
      · simp [hp1]
    rw [Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hzero u v))]
    simp [hpq]

/-- Columns of a unitary matrix are orthonormal. -/
theorem unitary_col_inner {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (x y : Fin d) :
    (∑ j : Fin d, conj ((U : Matrix (Fin d) (Fin d) ℂ) j x)
        * (U : Matrix (Fin d) (Fin d) ℂ) j y) = if x = y then (1 : ℂ) else 0 := by
  classical
  have h : ((U : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U : Matrix (Fin d) (Fin d) ℂ)) x y
      = (1 : Matrix (Fin d) (Fin d) ℂ) x y := by
    rw [← Matrix.star_eq_conjTranspose, Matrix.UnitaryGroup.star_mul_self]
  rw [Matrix.mul_apply] at h
  simp only [Matrix.conjTranspose_apply, RCLike.star_def] at h
  rw [h, Matrix.one_apply]

/-- **The ideal MUB measurement is perfect**: its effects are mutually orthogonal. -/
theorem trace_mubEffect_mul_mubEffect {d : ℕ} (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (x y : Fin d) :
    (mubEffect U x * mubEffect U y).trace = if x = y then ((d : ℂ) + 1) else 0 := by
  classical
  have hterm : ∀ (a : Fin (d+1)) (i : Fin d),
      (∑ b : Fin (d+1), ∑ j : Fin d,
          mubEffect U x (a, i) (b, j) * mubEffect U y (b, j) (a, i))
        = ∑ j : Fin d, ((U a : Matrix (Fin d) (Fin d) ℂ) i x
              * conj ((U a : Matrix (Fin d) (Fin d) ℂ) j x))
            * ((U a : Matrix (Fin d) (Fin d) ℂ) j y
              * conj ((U a : Matrix (Fin d) (Fin d) ℂ) i y)) := by
    intro a i
    rw [Finset.sum_eq_single a]
    · exact Finset.sum_congr rfl (fun j _ => by simp [mubEffect])
    · intro b _ hb
      exact Finset.sum_eq_zero (fun j _ => by simp [mubEffect, Ne.symm hb])
    · intro hc; exact absurd (Finset.mem_univ a) hc
  have hrow : ∀ a : Fin (d+1),
      (∑ i : Fin d, ∑ j : Fin d, ((U a : Matrix (Fin d) (Fin d) ℂ) i x
            * conj ((U a : Matrix (Fin d) (Fin d) ℂ) j x))
          * ((U a : Matrix (Fin d) (Fin d) ℂ) j y
            * conj ((U a : Matrix (Fin d) (Fin d) ℂ) i y)))
        = if x = y then (1 : ℂ) else 0 := by
    intro a
    have hre : ∀ i j : Fin d, ((U a : Matrix (Fin d) (Fin d) ℂ) i x
          * conj ((U a : Matrix (Fin d) (Fin d) ℂ) j x))
        * ((U a : Matrix (Fin d) (Fin d) ℂ) j y
          * conj ((U a : Matrix (Fin d) (Fin d) ℂ) i y))
        = (conj ((U a : Matrix (Fin d) (Fin d) ℂ) i y) * (U a : Matrix (Fin d) (Fin d) ℂ) i x)
          * (conj ((U a : Matrix (Fin d) (Fin d) ℂ) j x)
              * (U a : Matrix (Fin d) (Fin d) ℂ) j y) := by
      intro i j; ring
    rw [Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => hre i j)),
      ← Finset.sum_mul_sum, unitary_col_inner (U a) y x, unitary_col_inner (U a) x y]
    by_cases h : x = y
    · subst h; simp
    · simp [h]
  have hexp : (mubEffect U x * mubEffect U y).trace
      = ∑ a : Fin (d+1), ∑ i : Fin d, ∑ b : Fin (d+1), ∑ j : Fin d,
          mubEffect U x (a, i) (b, j) * mubEffect U y (b, j) (a, i) := by
    rw [Matrix.trace]
    simp only [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  rw [hexp, Finset.sum_congr rfl (fun a _ =>
    Finset.sum_congr rfl (fun i _ => hterm a i))]
  rw [Finset.sum_congr rfl (fun a _ => hrow a), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  by_cases h : x = y
  · rw [if_pos h, if_pos h, mul_one]
    push_cast
    ring
  · rw [if_neg h, if_neg h, mul_zero]

/-- The ideal measurement returns the prepared outcome with certainty. -/
theorem trace_mubEffect_mul_mubState {d : ℕ} (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (x y : Fin d) :
    (mubEffect U x * mubState U y).trace = if x = y then (1 : ℂ) else 0 := by
  classical
  have hne : ((d : ℂ) + 1) ≠ 0 := by
    have h : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    simpa using h
  rw [mubState, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
    trace_mubEffect_mul_mubEffect]
  by_cases h : x = y
  · rw [if_pos h, if_pos h]
    field_simp
  · rw [if_neg h, if_neg h, mul_zero]

/-- The rank-one projector onto column `g` of `U`. -/
def rk1 {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (g : Fin d) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.of fun z y => (U : Matrix (Fin d) (Fin d) ℂ) z g
    * conj ((U : Matrix (Fin d) (Fin d) ℂ) y g)

theorem rk1_posSemidef {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (g : Fin d) :
    (rk1 U g).PosSemidef := by
  classical
  set W : Matrix (Fin d) Unit ℂ :=
    Matrix.of fun z _ => (U : Matrix (Fin d) (Fin d) ℂ) z g with hW
  have hfac : rk1 U g = W * Wᴴ := by
    ext z y
    rw [Matrix.mul_apply]
    simp [hW, rk1, Matrix.conjTranspose_apply, RCLike.star_def]
  rw [hfac]
  have h := Matrix.posSemidef_conjTranspose_mul_self (Wᴴ)
  rwa [Matrix.conjTranspose_conjTranspose] at h

theorem rk1_trace {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (g : Fin d) :
    (rk1 U g).trace = 1 := by
  classical
  rw [Matrix.trace]
  have h : ∀ i : Fin d, (rk1 U g).diag i
      = conj ((U : Matrix (Fin d) (Fin d) ℂ) i g) * (U : Matrix (Fin d) (Fin d) ℂ) i g := by
    intro i
    rw [Matrix.diag_apply, rk1, Matrix.of_apply]
    ring
  rw [Finset.sum_congr rfl (fun i _ => h i), unitary_col_inner U g g, if_pos rfl]

/-- The ideal MUB effect is block diagonal with rank-one blocks. -/
theorem mubEffect_eq_sum {d : ℕ} (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) :
    mubEffect U x = ∑ a : Fin (d+1), pr a ⊗ₖ rk1 (U a) x := by
  classical
  ext p q
  rw [Matrix.sum_apply]
  have hterm : ∀ a : Fin (d+1), (pr a ⊗ₖ rk1 (U a) x) p q
      = if p.1 = q.1 ∧ p.1 = a then rk1 (U a) x p.2 q.2 else 0 := by
    intro a
    rw [Matrix.kroneckerMap_apply, pr, Matrix.diagonal_apply]
    by_cases h1 : p.1 = q.1
    · by_cases h2 : p.1 = a <;> simp [h1, h2]
    · simp [h1]
  rw [Finset.sum_congr rfl (fun a _ => hterm a)]
  by_cases h : p.1 = q.1
  · rw [Finset.sum_eq_single p.1]
    · rw [if_pos ⟨h, rfl⟩, mubEffect, rk1]
      simp only [Matrix.of_apply]
      rw [if_pos h]
    · intro b _ hb
      rw [if_neg (fun hc => hb hc.2.symm)]
    · intro hc; exact absurd (Finset.mem_univ p.1) hc
  · rw [Finset.sum_eq_zero (fun a _ => if_neg (fun hc => h hc.1))]
    simp [mubEffect, h]

theorem mubEffect_posSemidef {d : ℕ} (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin d) : (mubEffect U x).PosSemidef := by
  classical
  rw [mubEffect_eq_sum]
  refine Matrix.nonneg_iff_posSemidef.mp (Finset.sum_nonneg (fun a _ => ?_))
  exact Matrix.nonneg_iff_posSemidef.mpr ((pr_posSemidef a).kronecker (rk1_posSemidef (U a) x))

theorem mubEffect_trace {d : ℕ} (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ) (x : Fin d) :
    (mubEffect U x).trace = (d : ℂ) + 1 := by
  classical
  rw [mubEffect_eq_sum, Matrix.trace_sum]
  have h : ∀ a : Fin (d+1), (pr a ⊗ₖ rk1 (U a) x).trace = 1 := by
    intro a
    rw [Matrix.trace_kronecker, pr_trace, rk1_trace, one_mul]
  rw [Finset.sum_congr rfl (fun a _ => h a), Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  push_cast
  ring

/-- The MUB ensemble members are density matrices. -/
theorem mubState_isDensityMatrix {d : ℕ} (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (x : Fin d) : IsDensityMatrix (mubState U x) := by
  have hne : ((d : ℂ) + 1) ≠ 0 := by
    have h : ((d + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero d)
    simpa using h
  refine ⟨?_, ?_⟩
  · rw [mubState]
    have hc : ((d : ℂ) + 1)⁻¹ = (((((d : ℝ) + 1)⁻¹ : ℝ)) : ℂ) := by
      push_cast
      ring
    rw [hc]
    refine DM.posSemidef_real_smul' _ ?_ _ (mubEffect_posSemidef U x)
    positivity
  · rw [mubState, Matrix.trace_smul, smul_eq_mul, mubEffect_trace, inv_mul_cancel₀ hne]

/-- **Corollary IV.2 (Beigi-Konig), conditional on Theorem IV.1.**  No instantaneous
measurement reproduces the MUB measurement: the classical-output channels are far apart
in diamond distance. -/
theorem instantaneous_measurement_impossible_of_bound {d l r : ℕ} (hd : 0 < d)
    (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (heta : IsDensityMatrix eta)
    (epsilon : ℝ) (hsize : (r : ℝ) ≤ epsilon * Real.sqrt (d : ℝ))
    (hIV1 : mubSuccess U s eta ≤ 2 * (r : ℝ) / Real.sqrt (d : ℝ)) :
    2 * (1 - 2*epsilon) ≤ 2 * diamondDistance
      (fun X => Matrix.diagonal fun x => (instantEffect s eta x * X).trace)
      (fun X => Matrix.diagonal fun x => (mubEffect U x * X).trace) := by
  classical
  have hdR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
  have hs : (0 : ℝ) < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hdR
  -- Theorem IV.1 plus the size hypothesis
  have heps : mubSuccess U s eta ≤ 2 * epsilon := by
    refine le_trans hIV1 ?_
    rw [div_le_iff₀ hs]
    nlinarith [hsize]
  -- a worst outcome
  obtain ⟨x0, -, hx0⟩ := Finset.exists_min_image (Finset.univ : Finset (Fin d))
    (fun x => effectProb (instantEffect s eta x) (mubState U x))
    ⟨⟨0, hd⟩, Finset.mem_univ _⟩
  have hp0 : effectProb (instantEffect s eta x0) (mubState U x0) ≤ mubSuccess U s eta := by
    have hsum : (d : ℝ) * effectProb (instantEffect s eta x0) (mubState U x0)
        ≤ ∑ x, effectProb (instantEffect s eta x) (mubState U x) := by
      calc (d : ℝ) * effectProb (instantEffect s eta x0) (mubState U x0)
          = ∑ _x : Fin d, effectProb (instantEffect s eta x0) (mubState U x0) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ ∑ x, effectProb (instantEffect s eta x) (mubState U x) :=
            Finset.sum_le_sum (fun x _ => hx0 x (Finset.mem_univ x))
    rw [mubSuccess]
    calc effectProb (instantEffect s eta x0) (mubState U x0)
        = (d : ℝ)⁻¹ * ((d : ℝ) * effectProb (instantEffect s eta x0) (mubState U x0)) := by
          field_simp
      _ ≤ (d : ℝ)⁻¹ * ∑ x, effectProb (instantEffect s eta x) (mubState U x) :=
          mul_le_mul_of_nonneg_left hsum (le_of_lt (inv_pos.mpr hdR))
  -- the test state and its total weight
  have hsigD : IsDensityMatrix (mubState U x0) := mubState_isDensityMatrix U x0
  have htot : ∑ x : Fin d, (instantEffect s eta x * mubState U x0).trace = 1 := by
    have h1 : ∑ x : Fin d, (instantEffect s eta x * mubState U x0).trace
        = ((∑ x : Fin d, instantEffect s eta x) * mubState U x0).trace := by
      rw [Matrix.sum_mul, Matrix.trace_sum]
    rw [h1, sum_instantEffect s eta heta.2, Matrix.one_mul, hsigD.2]
  -- the sum of outcome discrepancies is at least twice the error on `x0`
  have hkey : 2 * ‖(instantEffect s eta x0 * mubState U x0).trace - 1‖
      ≤ ∑ x : Fin d, ‖(instantEffect s eta x * mubState U x0).trace
          - (mubEffect U x * mubState U x0).trace‖ := by
    have hid : ∀ x : Fin d, (mubEffect U x * mubState U x0).trace
        = (if x = x0 then (1 : ℂ) else 0) := fun x => trace_mubEffect_mul_mubState U x x0
    rw [Finset.sum_congr rfl (fun x _ => by rw [hid x])]
    have hsplit : ∑ x : Fin d, ‖(instantEffect s eta x * mubState U x0).trace
          - (if x = x0 then (1 : ℂ) else 0)‖
        = ‖(instantEffect s eta x0 * mubState U x0).trace - 1‖
          + ∑ x ∈ Finset.univ.erase x0, ‖(instantEffect s eta x * mubState U x0).trace‖ := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x0), if_pos rfl]
      congr 1
      refine Finset.sum_congr rfl (fun x hx => ?_)
      rw [if_neg (Finset.ne_of_mem_erase hx), sub_zero]
    have hrest : ∑ x ∈ Finset.univ.erase x0, (instantEffect s eta x * mubState U x0).trace
        = 1 - (instantEffect s eta x0 * mubState U x0).trace := by
      have h := Finset.add_sum_erase (Finset.univ : Finset (Fin d))
        (fun x => (instantEffect s eta x * mubState U x0).trace) (Finset.mem_univ x0)
      rw [htot] at h
      exact eq_sub_of_add_eq' h
    rw [hsplit]
    have hnorm : ‖(1 : ℂ) - (instantEffect s eta x0 * mubState U x0).trace‖
        ≤ ∑ x ∈ Finset.univ.erase x0, ‖(instantEffect s eta x * mubState U x0).trace‖ := by
      rw [← hrest]
      exact norm_sum_le _ _
    have hrev : ‖(1 : ℂ) - (instantEffect s eta x0 * mubState U x0).trace‖
        = ‖(instantEffect s eta x0 * mubState U x0).trace - 1‖ := norm_sub_rev _ _
    linarith [hnorm, hrev.symm.le, hrev.le]
  -- the diamond-distance lower bound
  show 2 * (1 - 2*epsilon) ≤ 2 * diamondDistance (measChannel (instantEffect s eta))
      (measChannel (mubEffect U))
  have hrho : IsDensityMatrix (pr ((⟨0, Nat.succ_pos d⟩, ⟨0, hd⟩) : Fin (d+1) × Fin d)
      ⊗ₖ mubState U x0) := isDensityMatrix_pr_kronecker _ hsigD
  have hlow := DM.le_diamondDistance (measChannel (instantEffect s eta))
    (measChannel (mubEffect U)) _
    (traceNorm_idTensor_measChannel_diff_le (instantEffect s eta) (mubEffect U))
    (pr ((⟨0, Nat.succ_pos d⟩, ⟨0, hd⟩) : Fin (d+1) × Fin d) ⊗ₖ mubState U x0) hrho
  have hsum2 := sum_abs_le_traceNorm_product (instantEffect s eta) (mubEffect U)
    ((⟨0, Nat.succ_pos d⟩, ⟨0, hd⟩) : Fin (d+1) × Fin d) (mubState U x0)
  -- and the real-part estimate
  have hre : 1 - effectProb (instantEffect s eta x0) (mubState U x0)
      ≤ ‖(instantEffect s eta x0 * mubState U x0).trace - 1‖ := by
    have h := Complex.re_le_norm ((1 : ℂ) - (instantEffect s eta x0 * mubState U x0).trace)
    rw [norm_sub_rev] at h
    simpa [effectProb] using h
  have hfinal : 1 - 2*epsilon ≤ ‖(instantEffect s eta x0 * mubState U x0).trace - 1‖ := by
    have : effectProb (instantEffect s eta x0) (mubState U x0) ≤ 2 * epsilon :=
      le_trans hp0 heps
    linarith
  linarith [hkey, hsum2, hlow, hfinal]

/-- **Corollary IV.2 (Beigi-Konig, arXiv:1101.1065v3, PDF p.12).**  Unconditional. -/
theorem instantaneous_measurement_impossible_full {d l r : ℕ} (hd : 0 < d)
    (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ) (hU : IsMUB d U)
    (s : InstantMeasurement (d+1) d l r d)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (heta : IsDensityMatrix eta)
    (epsilon : ℝ) (hsize : (r : ℝ) ≤ epsilon * Real.sqrt (d : ℝ)) :
    2 * (1 - 2*epsilon) ≤ 2 * diamondDistance
      (fun X => Matrix.diagonal fun x => (instantEffect s eta x * X).trace)
      (fun X => Matrix.diagonal fun x => (mubEffect U x * X).trace) :=
  instantaneous_measurement_impossible_of_bound hd U s eta heta epsilon hsize
    (IV1.instantaneous_identification_bound_full hd U hU s eta heta)

end COR2

end

-- ===== the target theorem, at top level =====

noncomputable section

open QAlgorithms
open QAlgorithms.Papers.Independent.Intake100.P57
open QAlgorithms.Papers.Independent.Information100.P34 (diamondDistance)

attribute [local instance] Classical.propDecidable

attribute [local instance] Classical.decEq

/-- Corollary IV.2, PDF p.12, with the probability effects of (13), p.11,
corrected as documented in mubEffect. No additional epsilon<1/2 hypothesis:
the lower bound may be uninformative. Alice has d+1 basis-label states. -/
theorem solution (d l r : ℕ) (hd : 0 < d)
    (hprime : ∃ p k : ℕ, Nat.Prime p ∧ d = p^k) (hl : 0 < l) (hr : 0 < r)
    (U : Fin (d+1) → Matrix.unitaryGroup (Fin d) ℂ) (hU : IsMUB d U)
    (eta : Matrix (Fin l × Fin r) (Fin l × Fin r) ℂ) (heta : IsDensityMatrix eta)
    (s : InstantMeasurement (d+1) d l r d) (epsilon : ℝ)
    (hsize : (r : ℝ) ≤ epsilon * Real.sqrt (d : ℝ)) :
    2 * (1 - 2*epsilon) ≤ 2 * diamondDistance
      (fun X => Matrix.diagonal fun x => (instantEffect s eta x * X).trace)
      (fun X => Matrix.diagonal fun x => (mubEffect U x * X).trace) :=
  COR2.instantaneous_measurement_impossible_full hd U hU s eta heta epsilon hsize

end
