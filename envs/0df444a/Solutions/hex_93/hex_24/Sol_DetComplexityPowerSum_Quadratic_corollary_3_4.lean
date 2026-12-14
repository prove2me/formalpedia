-- Prove2me | solution 1 for DetComplexityPowerSum.Quadratic.corollary_3_4
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T14:21:34.600548+00:00
-- url     : https://prove2.me/submissions/9dca0e49-0235-4724-9028-709e4f91eb90

import Mathlib
import Definitions.hex_9a.hex_1c.Def_PermanentCubic
import Definitions.hex_52.hex_fe.Def_DetComplexityPowerSum_Quadratic_KernelNormalizers
open Matrix MvPolynomial OAI.PermanentBorder

open DetComplexityPowerSum.Quadratic

namespace P2M_93243478

/-- Leibniz rule for a finite product. -/
theorem derivation_prod {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (D : Derivation A R R) {ι : Type*} [DecidableEq ι] (s : Finset ι) (f : ι → R) :
    D (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * D (f i) := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Derivation.leibniz, ih, Finset.sum_insert ha,
      Finset.erase_insert ha]
    simp only [smul_eq_mul]
    rw [add_comm, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hai : a ≠ i := fun h => ha (h ▸ hi)
    rw [Finset.erase_insert_of_ne hai,
      Finset.prod_insert (fun h => ha (Finset.mem_of_mem_erase h))]
    ring

/-- Jacobi's formula for a derivation: `D (det P) = tr (adj P · D P)`. -/
theorem derivation_det {A R : Type*} [CommRing A] [CommRing R] [Algebra A R]
    (D : Derivation A R R) {m : ℕ} (P : Matrix (Fin m) (Fin m) R) :
    D P.det = ∑ i, ∑ k, P.adjugate i k * D (P k i) := by
  have key : ∀ i, ∑ k, P.adjugate i k * D (P k i) =
      (P.updateCol i (fun k => D (P k i))).det := by
    intro i
    rw [← cramer_apply, cramer_eq_adjugate_mulVec]
    simp [mulVec, dotProduct]
  simp_rw [key]
  rw [det_apply', map_sum]
  simp_rw [det_apply']
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  rw [Derivation.leibniz, derivation_prod, Derivation.map_intCast, smul_zero, add_zero,
    smul_eq_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), updateCol_self,
    Finset.prod_congr rfl (fun j hj => updateCol_ne (Finset.ne_of_mem_erase hj))]
  ring

/-- The polynomial matrix `M₀ + ∑ Xᵥ Mᵥ`. -/
noncomputable def polyMat {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) : Matrix (Fin m) (Fin m) (MvPolynomial (Fin n) ℂ) :=
  fun i j => C (M₀ i j) + ∑ v, C (M v i j) * X v

theorem affine_eq_det {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) :
    affineMatrixPolynomial m M₀ M = (polyMat M₀ M).det := rfl

theorem mapMatrix_polyMat {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ) :
    (eval a).mapMatrix (polyMat M₀ M) = pencil M₀ M a := by
  ext i j
  simp only [RingHom.mapMatrix_apply, map_apply, polyMat, pencil, Matrix.add_apply, Matrix.sum_apply,
    Matrix.smul_apply, smul_eq_mul, eval_add, eval_C, eval_sum, eval_mul, eval_X]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_comm _ _)

theorem eval_affine {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ) :
    eval a (affineMatrixPolynomial m M₀ M) = (pencil M₀ M a).det := by
  rw [affine_eq_det, RingHom.map_det, mapMatrix_polyMat]

/-- Partial derivatives of `det (M₀ + ∑ xᵥ Mᵥ)` at `a`: `tr (adj M(a) · Mₗ)`. -/
theorem eval_pderiv_affine {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ) (l : Fin n) :
    eval a (pderiv l (affineMatrixPolynomial m M₀ M)) =
      ∑ i, ∑ k, (pencil M₀ M a).adjugate i k * M l k i := by
  have hadj : ∀ i k, eval a ((polyMat M₀ M).adjugate i k) = (pencil M₀ M a).adjugate i k := by
    intro i k
    rw [← mapMatrix_polyMat M₀ M a, ← RingHom.map_adjugate]
    rfl
  have hder : ∀ k i, eval a (pderiv l (polyMat M₀ M k i)) = M l k i := by
    intro k i
    simp [polyMat, pderiv_X, Pi.single_apply]
  rw [affine_eq_det, derivation_det (pderiv l) (polyMat M₀ M), map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  rw [map_mul, hadj, hder]

theorem ker_span {m : ℕ} (B : Matrix (Fin m) (Fin m) ℂ) (hrank : B.rank + 1 = m)
    (v : Fin m → ℂ) (hv : v ≠ 0) (hBv : B *ᵥ v = 0) (w : Fin m → ℂ) (hw : B *ᵥ w = 0) :
    ∃ c : ℂ, w = c • v := by
  have h1 := LinearMap.finrank_range_add_finrank_ker B.mulVecLin
  have hr : Module.finrank ℂ (LinearMap.range B.mulVecLin) = B.rank := rfl
  rw [hr, Module.finrank_fin_fun] at h1
  have hk : Module.finrank ℂ (LinearMap.ker B.mulVecLin) = 1 := by omega
  have hvk : v ∈ LinearMap.ker B.mulVecLin := by simpa [LinearMap.mem_ker] using hBv
  have hwk : w ∈ LinearMap.ker B.mulVecLin := by simpa [LinearMap.mem_ker] using hw
  obtain ⟨c, hc⟩ := (finrank_eq_one_iff_of_nonzero' (⟨v, hvk⟩ : LinearMap.ker B.mulVecLin)
    (by simpa using hv)).mp hk ⟨w, hwk⟩
  refine ⟨c, ?_⟩
  have := congrArg Subtype.val hc
  simpa using this.symm

theorem adj_ne_zero {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hrank : A.rank + 1 = m) :
    A.adjugate ≠ 0 := by
  obtain ⟨V, U, e, hV, hU, hVU⟩ := Matrix.exists_rank_normal_form A
  intro hA
  have h1 : (V * A * U).adjugate = 0 := by
    rw [adjugate_mul_distrib, adjugate_mul_distrib, hA]; simp
  rw [hVU, adjugate_submatrix_equiv_self, ← diagonal_one, ← diagonal_zero, fromBlocks_diagonal,
    adjugate_diagonal] at h1
  have hpos : 0 < Fintype.card (Fin m) - A.rank := by simp; omega
  set i0 : Fin A.rank ⊕ Fin (Fintype.card (Fin m) - A.rank) := Sum.inr ⟨0, hpos⟩ with hi0
  have := congrFun (congrFun h1 (e.symm i0)) (e.symm i0)
  simp only [submatrix_apply, Equiv.apply_symm_apply, diagonal_apply_eq, Matrix.zero_apply] at this
  rw [Finset.prod_eq_zero_iff] at this
  obtain ⟨j, hj, hj0⟩ := this
  rcases j with k | k
  · simp at hj0
  · apply (Finset.mem_erase.mp hj).1
    rw [hi0, Sum.inr.injEq]
    ext
    have := k.isLt
    simp only [Fintype.card_fin] at this
    dsimp only
    omega

/-- Claim 3.2: a corank-one matrix has adjugate `λ v uᵀ` with `λ ≠ 0`. -/
theorem adj_main {m : ℕ} (A : Matrix (Fin m) (Fin m) ℂ) (hrank : A.rank + 1 = m)
    (u v : Fin m → ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hleft : u ᵥ* A = 0) (hright : A *ᵥ v = 0) :
    ∃ lam : ℂ, lam ≠ 0 ∧ A.adjugate = lam • vecMulVec v u := by
  have hdet : A.det = 0 := by
    by_contra h
    have := Matrix.rank_of_det_ne_zero h
    simp at this
    omega
  have hAadj : A * A.adjugate = 0 := by rw [mul_adjugate, hdet, zero_smul]
  have hadjA : A.adjugate * A = 0 := by rw [adjugate_mul, hdet, zero_smul]
  have hcol : ∀ j, ∃ c : ℂ, (fun i => A.adjugate i j) = c • v := by
    intro j
    apply ker_span A hrank v hv hright
    ext i
    have := congrFun (congrFun hAadj i) j
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct] using this
  have hrankT : Aᵀ.rank + 1 = m := by rw [rank_transpose]; exact hrank
  have hrow : ∀ i, ∃ d : ℂ, (fun j => A.adjugate i j) = d • u := by
    intro i
    apply ker_span Aᵀ hrankT u hu (by rw [mulVec_transpose]; exact hleft)
    ext k
    have := congrFun (congrFun hadjA i) k
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, mul_comm] using this
  choose c hc using hcol
  choose d hd using hrow
  obtain ⟨i0, hi0⟩ : ∃ i0, v i0 ≠ 0 := Function.ne_iff.mp hv
  have key : ∀ i j, A.adjugate i j = d i0 / v i0 * (v i * u j) := by
    intro i j
    have h1 := congrFun (hc j) i
    have h2 := congrFun (hc j) i0
    have h3 := congrFun (hd i0) j
    simp only [Pi.smul_apply, smul_eq_mul] at h1 h2 h3
    rw [h1]
    have hcj : c j = d i0 * u j / v i0 := by
      rw [eq_div_iff hi0, ← h2, ← h3]
    rw [hcj]
    field_simp
  refine ⟨d i0 / v i0, ?_, ?_⟩
  · intro h0
    apply adj_ne_zero A hrank
    ext i j
    rw [key, h0, zero_mul, Matrix.zero_apply]
  · ext i j
    rw [key, Matrix.smul_apply, vecMulVec_apply, smul_eq_mul]

end P2M_93243478

theorem solution {n m : ℕ} (M₀ : Matrix (Fin m) (Fin m) ℂ)
    (M : Fin n → Matrix (Fin m) (Fin m) ℂ) (a : Fin n → ℂ)
    (hrank : (pencil M₀ M a).rank + 1 = m)
    (u v : Fin m → ℂ) (hu : u ≠ 0) (hv : v ≠ 0)
    (hleft : u ᵥ* pencil M₀ M a = 0) (hright : pencil M₀ M a *ᵥ v = 0) :
    ∃ lam : ℂ, lam ≠ 0 ∧ ∀ i : Fin n,
      eval a (pderiv i (affineMatrixPolynomial m M₀ M)) = lam * (u ⬝ᵥ (M i *ᵥ v)) := by
  obtain ⟨lam, hlam, hadj⟩ := P2M_93243478.adj_main _ hrank u v hu hv hleft hright
  refine ⟨lam, hlam, fun l => ?_⟩
  rw [P2M_93243478.eval_pderiv_affine, hadj]
  simp only [Matrix.smul_apply, vecMulVec_apply, smul_eq_mul, dotProduct, mulVec, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k _ => Finset.sum_congr rfl (fun i _ => ?_))
  ring


