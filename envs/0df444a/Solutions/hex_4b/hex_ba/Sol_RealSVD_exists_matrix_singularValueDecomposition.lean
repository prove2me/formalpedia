-- Prove2me | solution 1 for RealSVD.exists_matrix_singularValueDecomposition
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-09T01:19:06.38687+00:00
-- url     : https://prove2.me/submissions/1198382b-bbb0-40d8-a0c0-70db8dd4cc9e

import Mathlib

open scoped InnerProductSpace Matrix BigOperators

noncomputable section

namespace RealSVD

variable {n : Type*} [Fintype n] [DecidableEq n]

abbrev gram (T : Matrix n n ℝ) : Matrix n n ℝ := Tᴴ * T

abbrev gramHermitian (T : Matrix n n ℝ) : (gram T).IsHermitian :=
  Matrix.isHermitian_conjTranspose_mul_self T

noncomputable def rightBasis (T : Matrix n n ℝ) :
    OrthonormalBasis n ℝ (EuclideanSpace ℝ n) :=
  (gramHermitian T).eigenvectorBasis

noncomputable def sigma (T : Matrix n n ℝ) (i : n) : ℝ :=
  Real.sqrt ((gramHermitian T).eigenvalues i)

lemma sigma_nonneg (T : Matrix n n ℝ) (i : n) : 0 ≤ sigma T i :=
  Real.sqrt_nonneg _

lemma sigma_sq (T : Matrix n n ℝ) (i : n) :
    sigma T i ^ 2 = (gramHermitian T).eigenvalues i :=
  Real.sq_sqrt (Matrix.eigenvalues_conjTranspose_mul_self_nonneg T i)

noncomputable def rawLeft (T : Matrix n n ℝ) (i : n) : EuclideanSpace ℝ n :=
  if sigma T i = 0 then 0 else
    (sigma T i)⁻¹ • T.toEuclideanLin (rightBasis T i)

lemma gram_mulVec_rightBasis (T : Matrix n n ℝ) (j : n) :
    gram T *ᵥ (rightBasis T j).ofLp =
      (gramHermitian T).eigenvalues j • (rightBasis T j).ofLp :=
  (gramHermitian T).mulVec_eigenvectorBasis j

lemma gram_apply_rightBasis (T : Matrix n n ℝ) (j : n) :
    (LinearMap.adjoint T.toEuclideanLin ∘ₗ T.toEuclideanLin) (rightBasis T j) =
      (gramHermitian T).eigenvalues j • rightBasis T j := by
  rw [LinearMap.comp_apply, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  ext k
  have h := congrFun (gram_mulVec_rightBasis T j) k
  simpa only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, ← Matrix.mulVec_mulVec,
    WithLp.ofLp_smul, Pi.smul_apply, RCLike.real_smul_eq_coe_smul] using h

lemma inner_image_image (T : Matrix n n ℝ) (i j : n) :
    inner ℝ (T.toEuclideanLin (rightBasis T i)) (T.toEuclideanLin (rightBasis T j)) =
      (gramHermitian T).eigenvalues j * inner ℝ (rightBasis T i) (rightBasis T j) := by
  rw [← LinearMap.adjoint_inner_right]
  change inner ℝ (rightBasis T i)
    ((LinearMap.adjoint T.toEuclideanLin ∘ₗ T.toEuclideanLin) (rightBasis T j)) = _
  rw [gram_apply_rightBasis, inner_smul_right]

lemma orthonormal_rawLeft (T : Matrix n n ℝ) :
    Orthonormal ℝ (({i | sigma T i ≠ 0} : Set n).domRestrict (rawLeft T)) := by
  rw [orthonormal_iff_ite]
  rintro ⟨i, hi⟩ ⟨j, hj⟩
  change sigma T i ≠ 0 at hi
  change sigma T j ≠ 0 at hj
  simp only [Set.domRestrict_apply, rawLeft, if_neg hi, if_neg hj,
    real_inner_smul_left, real_inner_smul_right, inner_image_image,
    orthonormal_iff_ite.mp (rightBasis T).orthonormal]
  by_cases hij : i = j
  · subst j
    simp only [if_pos rfl]
    field_simp
    nlinarith [sigma_sq T i]
  · have hij' : (⟨i, hi⟩ : {i | sigma T i ≠ 0}) ≠ ⟨j, hj⟩ := by
      intro h
      exact hij (congrArg Subtype.val h)
    simp [hij, hij']

noncomputable def leftBasis (T : Matrix n n ℝ) :
    OrthonormalBasis n ℝ (EuclideanSpace ℝ n) :=
  Classical.choose ((orthonormal_rawLeft T).exists_orthonormalBasis_extension_of_card_eq
    (by simp))

lemma leftBasis_eq_rawLeft (T : Matrix n n ℝ) {i : n} (hi : sigma T i ≠ 0) :
    leftBasis T i = rawLeft T i :=
  Classical.choose_spec
    ((orthonormal_rawLeft T).exists_orthonormalBasis_extension_of_card_eq (by simp)) i hi

lemma image_rightBasis (T : Matrix n n ℝ) (i : n) :
    T.toEuclideanLin (rightBasis T i) = sigma T i • leftBasis T i := by
  by_cases hi : sigma T i = 0
  · have hl : (gramHermitian T).eigenvalues i = 0 := by
      rw [← sigma_sq T i, hi]
      norm_num
    have hzero : T.toEuclideanLin (rightBasis T i) = 0 := by
      rw [← LinearMap.mem_ker, ← LinearMap.ker_adjoint_comp_self, LinearMap.mem_ker,
        gram_apply_rightBasis, hl, zero_smul]
    simp [hi, hzero]
  · rw [leftBasis_eq_rawLeft T hi, rawLeft, if_neg hi, smul_smul]
    simp [hi]

/-- Rank-aware singular value decomposition, expressed using orthonormal bases. -/
theorem exists_singularValueDecomposition (T : Matrix n n ℝ) :
    ∃ (U V : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (s : n → ℝ),
      (∀ i, 0 ≤ s i) ∧ ∀ i, T.toEuclideanLin (V i) = s i • U i := by
  exact ⟨leftBasis T, rightBasis T, sigma T, sigma_nonneg T, image_rightBasis T⟩

end RealSVD

namespace RealSVD

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Matrix whose columns are the vectors of an orthonormal basis. -/
noncomputable def basisMatrix (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) : Matrix n n ℝ :=
  (EuclideanSpace.basisFun n ℝ).toBasis.toMatrix b.toBasis

lemma basisMatrix_apply (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) (i j : n) :
    basisMatrix b i j = (b j).ofLp i := by
  rfl

lemma basisMatrix_mem_unitary (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n)) :
    basisMatrix b ∈ Matrix.unitaryGroup n ℝ :=
  (EuclideanSpace.basisFun n ℝ).toMatrix_orthonormalBasis_mem_unitary b

lemma basisMatrix_mulVec_single (b : OrthonormalBasis n ℝ (EuclideanSpace ℝ n))
    (j : n) (x : ℝ) : basisMatrix b *ᵥ Pi.single j x = x • (b j).ofLp := by
  rw [Matrix.mulVec_single]
  ext i
  simp [basisMatrix_apply, mul_comm]

lemma mul_basisMatrix (T : Matrix n n ℝ) :
    T * basisMatrix (rightBasis T) =
      basisMatrix (leftBasis T) * Matrix.diagonal (sigma T) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, basisMatrix_mulVec_single]
  rw [← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, basisMatrix_mulVec_single]
  simp only [mul_one, one_smul]
  simpa only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using
    congrArg WithLp.ofLp (image_rightBasis T j)

/-- Matrix-form real singular value decomposition, including rank-deficient matrices. -/
theorem exists_matrix_singularValueDecomposition (T : Matrix n n ℝ) :
    ∃ U V : Matrix n n ℝ, ∃ s : n → ℝ,
      U ∈ Matrix.unitaryGroup n ℝ ∧ V ∈ Matrix.unitaryGroup n ℝ ∧
      (∀ i, 0 ≤ s i) ∧ T = U * Matrix.diagonal s * Vᵀ := by
  let U := basisMatrix (leftBasis T)
  let V := basisMatrix (rightBasis T)
  have hU : U ∈ Matrix.unitaryGroup n ℝ := basisMatrix_mem_unitary _
  have hV : V ∈ Matrix.unitaryGroup n ℝ := basisMatrix_mem_unitary _
  refine ⟨U, V, sigma T, hU, hV, sigma_nonneg T, ?_⟩
  have hVV : V * Vᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hV
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  calc
    T = T * 1 := by simp
    _ = T * (V * Vᵀ) := by rw [hVV]
    _ = (T * V) * Vᵀ := by rw [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal (sigma T)) * Vᵀ := by rw [mul_basisMatrix T]
    _ = U * Matrix.diagonal (sigma T) * Vᵀ := rfl

end RealSVD

#print axioms RealSVD.exists_matrix_singularValueDecomposition

open scoped InnerProductSpace Matrix BigOperators

noncomputable section

namespace RealSVD

variable {n : ℕ} [NeZero n]

/-- SVD with both orthogonal factors orientation-corrected to determinant one.
Singular values may be signed; this is the form needed for an SO(3) lift. -/
theorem exists_oriented_svd_orthonormalBases (T : Matrix (Fin n) (Fin n) ℝ) :
    ∃ d : Fin n → ℝ, ∃ u v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)),
      u.toBasis.orientation = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation ∧
      v.toBasis.orientation = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation ∧
      ∀ i, T.toEuclideanLin (v i) = d i • u i := by
  obtain ⟨u, v, d, hd, hT⟩ := exists_singularValueDecomposition T
  let o : Orientation ℝ (EuclideanSpace ℝ (Fin n)) (Fin n) :=
    (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation
  let u' := u.adjustToOrientation o
  let v' := v.adjustToOrientation o
  have hu : u'.toBasis.orientation = o := u.orientation_adjustToOrientation o
  have hv : v'.toBasis.orientation = o := v.orientation_adjustToOrientation o
  have hi (i : Fin n) : ∃ e : ℝ, T.toEuclideanLin (v' i) = e • u' i := by
    dsimp only [u', v']
    rcases u.adjustToOrientation_apply_eq_or_eq_neg o i with hui | hui <;>
      rcases v.adjustToOrientation_apply_eq_or_eq_neg o i with hvi | hvi
    · exact ⟨d i, by rw [hui, hvi]; exact hT i⟩
    · refine ⟨-d i, ?_⟩
      rw [hui, hvi, map_neg, hT]
      simp
    · refine ⟨-d i, ?_⟩
      rw [hui, hvi]
      rw [hT i]
      simp
    · refine ⟨d i, ?_⟩
      rw [hui, hvi, map_neg, hT]
      simp
  choose d' hd' using hi
  exact ⟨d', u', v', hu, hv, hd'⟩

lemma mul_basisMatrix_of_bases (T : Matrix (Fin n) (Fin n) ℝ)
    (u v : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))) (d : Fin n → ℝ)
    (h : ∀ i, T.toEuclideanLin (v i) = d i • u i) :
    T * basisMatrix v = basisMatrix u * Matrix.diagonal d := by
  apply Matrix.ext_of_mulVec_single
  intro j
  rw [← Matrix.mulVec_mulVec, basisMatrix_mulVec_single]
  rw [← Matrix.mulVec_mulVec, Matrix.diagonal_mulVec_single, basisMatrix_mulVec_single]
  simp only [mul_one, one_smul]
  simpa only [Matrix.toEuclideanLin_apply, WithLp.ofLp_toLp, WithLp.ofLp_smul] using
    congrArg WithLp.ofLp (h j)

lemma basisMatrix_det_eq_one {u : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n))}
    (hu : u.toBasis.orientation = (EuclideanSpace.basisFun (Fin n) ℝ).toBasis.orientation) :
    (basisMatrix u).det = 1 := by
  have h := (EuclideanSpace.basisFun (Fin n) ℝ).det_to_matrix_orthonormalBasis_of_same_orientation
    u hu.symm
  simpa only [basisMatrix, Module.Basis.det_apply, OrthonormalBasis.coe_toBasis] using h

/-- Matrix SVD with both factors in SO(n), allowing signed diagonal entries. -/
theorem exists_special_matrix_singularValueDecomposition (T : Matrix (Fin n) (Fin n) ℝ) :
    ∃ U V : Matrix (Fin n) (Fin n) ℝ, ∃ d : Fin n → ℝ,
      U ∈ Matrix.unitaryGroup (Fin n) ℝ ∧ V ∈ Matrix.unitaryGroup (Fin n) ℝ ∧
      U.det = 1 ∧ V.det = 1 ∧ T = U * Matrix.diagonal d * Vᵀ := by
  obtain ⟨d, u, v, hu, hv, hT⟩ := exists_oriented_svd_orthonormalBases T
  let U := basisMatrix u
  let V := basisMatrix v
  have hU : U ∈ Matrix.unitaryGroup (Fin n) ℝ := basisMatrix_mem_unitary _
  have hV : V ∈ Matrix.unitaryGroup (Fin n) ℝ := basisMatrix_mem_unitary _
  refine ⟨U, V, d, hU, hV, basisMatrix_det_eq_one hu, basisMatrix_det_eq_one hv, ?_⟩
  have hVV : V * Vᵀ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hV
    simpa only [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using h
  calc
    T = T * 1 := by simp
    _ = T * (V * Vᵀ) := by rw [hVV]
    _ = (T * V) * Vᵀ := by rw [Matrix.mul_assoc]
    _ = (U * Matrix.diagonal d) * Vᵀ := by rw [mul_basisMatrix_of_bases T u v d hT]
    _ = U * Matrix.diagonal d * Vᵀ := rfl


end RealSVD

/-- Every square real matrix has a singular value decomposition with nonnegative singular
values and orthogonal factors. -/
theorem solution {n : Type*} [Fintype n] [DecidableEq n] (T : Matrix n n ℝ) :
    ∃ U V : Matrix n n ℝ, ∃ s : n → ℝ,
      U ∈ Matrix.unitaryGroup n ℝ ∧ V ∈ Matrix.unitaryGroup n ℝ ∧
      (∀ i, 0 ≤ s i) ∧ T = U * Matrix.diagonal s * Vᵀ :=
  RealSVD.exists_matrix_singularValueDecomposition T
