-- Prove2me | solution 1 for FrobeniusIdentityMinor.identity_submatrix_rank_bound
-- status  : ACCEPTED   (prove)
-- author  : @studer
-- created : 2026-12-12T16:28:14.603964+00:00
-- url     : https://prove2.me/submissions/e1614a5f-4c24-4609-97c8-d13822c43ac4

import Mathlib

open scoped BigOperators

namespace FrobeniusIdentityMinor

open WithLp

variable {𝕜 : Type*} [RCLike 𝕜]

private theorem sum_orthonormal_images_le {m n ι : Type*} [Fintype m] [Fintype n]
    [DecidableEq n] [Fintype ι] (A : Matrix m n 𝕜) (v : ι → EuclideanSpace 𝕜 n)
    (hv : Orthonormal 𝕜 v) :
    (∑ k : ι, ‖Matrix.toEuclideanLin A (v k)‖ ^ 2) ≤
      ∑ i : m, ∑ j : n, ‖A i j‖ ^ 2 := by
  simp only [EuclideanSpace.norm_sq_eq]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  let row : EuclideanSpace 𝕜 n := toLp 2 fun j ↦ star (A i j)
  have hstar : star (ofLp row) = A i := by
    funext j
    simp [row]
  have hinner (k : ι) :
      ‖inner 𝕜 (v k) row‖ = ‖Matrix.toEuclideanLin A (v k) i‖ := by
    rw [norm_inner_symm, EuclideanSpace.inner_eq_star_dotProduct, hstar]
    change ‖ofLp (v k) ⬝ᵥ A i‖ = ‖(A.mulVec (ofLp (v k))) i‖
    rw [Matrix.mulVec, dotProduct_comm]
  have hrow : ‖row‖ ^ 2 = ∑ j : n, ‖A i j‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [row]
  simpa only [hinner, hrow] using hv.sum_inner_products_le row (s := Finset.univ)

/-- The squared Frobenius distance from a square matrix to the identity is at least its nullity. -/
theorem identity_rank_bound {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n 𝕜) :
    (Fintype.card n : ℝ) - (B.rank : ℝ) ≤
      ∑ i : n, ∑ j : n, ‖(1 - B) i j‖ ^ 2 := by
  let L := Matrix.toEuclideanLin B
  let b := stdOrthonormalBasis 𝕜 (LinearMap.ker L)
  let v : Fin (Module.finrank 𝕜 (LinearMap.ker L)) → EuclideanSpace 𝕜 n :=
    fun k ↦ b k
  have hv : Orthonormal 𝕜 v := by
    change Orthonormal 𝕜 ((LinearMap.ker L).subtypeₗᵢ ∘ b)
    exact (LinearMap.ker L).subtypeₗᵢ.orthonormal_comp_iff.mpr b.orthonormal
  have hfix (k : Fin (Module.finrank 𝕜 (LinearMap.ker L))) :
      Matrix.toEuclideanLin (1 - B) (v k) = v k := by
    have hk : L (v k) = 0 := (b k).property
    simp only [map_sub, Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply]
    change v k - L (v k) = v k
    rw [hk, sub_zero]
  have hunit (k : Fin (Module.finrank 𝕜 (LinearMap.ker L))) :
      ‖Matrix.toEuclideanLin (1 - B) (v k)‖ ^ 2 = 1 := by
    rw [hfix k, hv.1 k, one_pow]
  have hbound := sum_orthonormal_images_le (1 - B) v hv
  simp only [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_one] at hbound
  have hr : B.rank = Module.finrank 𝕜 (LinearMap.range L) := by
    exact Matrix.rank_eq_finrank_range_toLin B
      (EuclideanSpace.basisFun n 𝕜).toBasis (EuclideanSpace.basisFun n 𝕜).toBasis
  have hnull := L.finrank_range_add_finrank_ker
  rw [finrank_euclideanSpace, ← hr] at hnull
  have hnullReal :
      (B.rank : ℝ) + (Module.finrank 𝕜 (LinearMap.ker L) : ℝ) = Fintype.card n := by
    exact_mod_cast hnull
  linarith

private theorem sum_embedding_le {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ↪ κ)
    (w : κ → ℝ) (hw : ∀ k, 0 ≤ w k) : (∑ i : ι, w (e i)) ≤ ∑ k : κ, w k := by
  rw [← Finset.sum_map]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun k _ _ ↦ hw k

/-- A matrix with an identity submatrix is separated in Frobenius norm from low-rank matrices. -/
theorem identity_submatrix_rank_bound {m n k : Type*} [Fintype m] [Fintype n] [Fintype k]
    [DecidableEq k] (A B : Matrix m n 𝕜) (r : k ↪ m) (c : k ↪ n)
    (hA : A.submatrix r c = (1 : Matrix k k 𝕜)) :
    (Fintype.card k : ℝ) - (B.rank : ℝ) ≤
      ∑ i : m, ∑ j : n, ‖(A - B) i j‖ ^ 2 := by
  have hrank := B.rank_submatrix_le r c
  have hsub := identity_rank_bound (B.submatrix r c)
  rw [← hA] at hsub
  change (Fintype.card k : ℝ) - ((B.submatrix r c).rank : ℝ) ≤
      ∑ u : k, ∑ v : k, ‖(A - B) (r u) (c v)‖ ^ 2 at hsub
  have hcols :
      (∑ u : k, ∑ v : k, ‖(A - B) (r u) (c v)‖ ^ 2) ≤
        ∑ u : k, ∑ j : n, ‖(A - B) (r u) j‖ ^ 2 := by
    exact Finset.sum_le_sum fun u _ ↦ sum_embedding_le c (fun j ↦ ‖(A - B) (r u) j‖ ^ 2) fun _ ↦ sq_nonneg _
  have hrows :
      (∑ u : k, ∑ j : n, ‖(A - B) (r u) j‖ ^ 2) ≤
        ∑ i : m, ∑ j : n, ‖(A - B) i j‖ ^ 2 :=
    sum_embedding_le r (fun i ↦ ∑ j : n, ‖(A - B) i j‖ ^ 2) fun _ ↦
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hrankReal : ((B.submatrix r c).rank : ℝ) ≤ (B.rank : ℝ) := by
    exact_mod_cast hrank
  exact (sub_le_sub_left hrankReal _).trans (hsub.trans (hcols.trans hrows))

end FrobeniusIdentityMinor

theorem solution {𝕜 : Type*} [RCLike 𝕜]
    {m n k : Type*} [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    (A B : Matrix m n 𝕜) (r : k ↪ m) (c : k ↪ n)
    (hA : A.submatrix r c = (1 : Matrix k k 𝕜)) :
    (Fintype.card k : ℝ) - (B.rank : ℝ) ≤
      ∑ i : m, ∑ j : n, ‖(A - B) i j‖ ^ 2 := by
  exact FrobeniusIdentityMinor.identity_submatrix_rank_bound A B r c hA
