-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P68.strictMarginFiniteStopping
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:22:56.326996+00:00
-- url     : https://prove2.me/submissions/72bf1e3f-6152-4a5b-b7d1-8aebe832be12

import Definitions.hex_3c.hex_3f.Def_QAlgorithms_Papers_Independent_Intakenext100_P68

noncomputable section

open MeasureTheory Filter

open scoped BigOperators Topology ComplexOrder

namespace H22

open Matrix
open QAlgorithms.Papers.Independent.Intakenext100.P68 (hermitianInverse)
open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)

section pinv
variable {K I : Type} [RCLike K] [Fintype I] [DecidableEq I]

lemma hinv_eq_cfc (A : Matrix I I K) (h : A.IsHermitian) :
    hermitianInverse A = cfc (fun t : ℝ => t⁻¹) A := by
  rw [Matrix.IsHermitian.cfc_eq h]; simp only [hermitianInverse, dif_pos h]

lemma hinv_herm (A : Matrix I I K) : (hermitianInverse A).IsHermitian := by
  by_cases h : A.IsHermitian
  · rw [hinv_eq_cfc A h]; exact (cfc_predicate (R := ℝ) _ A : IsSelfAdjoint _)
  · simp [hermitianInverse, dif_neg h]

lemma cont_spec (A : Matrix I I K) (f : ℝ → ℝ) : ContinuousOn f (spectrum ℝ A) := by
  rw [continuousOn_iff_continuous_domRestrict]; fun_prop

lemma hinv_ApA (A : Matrix I I K) (h : A.IsHermitian) : A * hermitianInverse A * A = A := by
  have hA : IsSelfAdjoint A := h
  have e : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A
  have key : cfc (fun t : ℝ => t) A * cfc (fun t : ℝ => t⁻¹) A * cfc (fun t : ℝ => t) A
      = cfc (fun t : ℝ => t) A := by
    rw [← cfc_mul _ _ A (cont_spec A _) (cont_spec A _),
      ← cfc_mul _ _ A (cont_spec A _) (cont_spec A _)]
    congr 1; funext t
    by_cases ht : t = 0
    · simp [ht]
    · field_simp
  rw [hinv_eq_cfc A h]; rwa [e] at key

lemma hinv_pAp (A : Matrix I I K) (h : A.IsHermitian) :
    hermitianInverse A * A * hermitianInverse A = hermitianInverse A := by
  have hA : IsSelfAdjoint A := h
  have e : cfc (fun t : ℝ => t) A = A := cfc_id' ℝ A
  have key : cfc (fun t : ℝ => t⁻¹) A * cfc (fun t : ℝ => t) A * cfc (fun t : ℝ => t⁻¹) A
      = cfc (fun t : ℝ => t⁻¹) A := by
    rw [← cfc_mul _ _ A (cont_spec A _) (cont_spec A _),
      ← cfc_mul _ _ A (cont_spec A _) (cont_spec A _)]
    congr 1; funext t
    by_cases ht : t = 0
    · simp [ht]
    · field_simp
  rw [hinv_eq_cfc A h]; rwa [e] at key

end pinv

section schur
variable {K : Type} [RCLike K] {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

lemma psd_factor {A : Matrix n n K} (hA : A.PosSemidef) : ∃ B : Matrix n n K, A = Bᴴ * B := by
  open scoped MatrixOrder in
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hA.nonneg
  exact ⟨B, rfl⟩

lemma psd_swap {A : Matrix n n K} {B : Matrix n m K} {C : Matrix m n K} {D : Matrix m m K}
    (h : (fromBlocks A B C D).PosSemidef) : (fromBlocks D C B A).PosSemidef := by
  have := h.submatrix (Sum.swap : m ⊕ n → n ⊕ m)
  rwa [fromBlocks_submatrix_sum_swap_sum_swap] at this

lemma psd_block11 {A : Matrix n n K} {B : Matrix n m K} {C : Matrix m n K} {D : Matrix m m K}
    (h : (fromBlocks A B C D).PosSemidef) : A.PosSemidef := by
  have := h.submatrix (Sum.inl : n → n ⊕ m)
  convert this using 1
  ext i j; rfl

lemma psd_block22 {A : Matrix n n K} {B : Matrix n m K} {C : Matrix m n K} {D : Matrix m m K}
    (h : (fromBlocks A B C D).PosSemidef) : D.PosSemidef := psd_block11 (psd_swap h)

lemma psd_blockdiag {A : Matrix n n K} {D : Matrix m m K} (hA : A.PosSemidef)
    (hD : D.PosSemidef) : (fromBlocks A 0 0 D).PosSemidef := by
  have h1 := hA.mul_mul_conjTranspose_same (fromRows (1 : Matrix n n K) (0 : Matrix m n K))
  have h2 := hD.mul_mul_conjTranspose_same (fromRows (0 : Matrix n m K) (1 : Matrix m m K))
  have := h1.add h2
  convert this using 1
  simp only [conjTranspose_fromRows_eq_fromCols_conjTranspose, fromRows_mul, mul_fromCols]
  ext (i | i) (j | j) <;> simp

lemma schur_fwd {P : Matrix n n K} {C : Matrix n m K} {D : Matrix m m K} {G : Matrix n n K}
    (hG : G.IsHermitian) (hGPG : G * P * G = G)
    (hM : (fromBlocks P C Cᴴ D).PosSemidef) : (D - Cᴴ * G * C).PosSemidef := by
  have h := hM.conjTranspose_mul_mul_same
    (fromBlocks (1 : Matrix n n K) (-(G * C)) (0 : Matrix m n K) (1 : Matrix m m K))
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at h
  have h2 := psd_block22 h
  convert h2 using 1
  have e : Cᴴ * G * P * (G * C) = Cᴴ * G * C := by
    rw [show Cᴴ * G * P * (G * C) = Cᴴ * (G * P * G) * C by simp only [Matrix.mul_assoc], hGPG]
  simp only [conjTranspose_neg, conjTranspose_mul, hG.eq, conjTranspose_one, Matrix.one_mul,
    Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, Matrix.add_mul, neg_neg, e]
  simp only [Matrix.mul_assoc]
  abel

lemma schur_ker {P : Matrix n n K} {C : Matrix n m K} {D : Matrix m m K}
    (hM : (fromBlocks P C Cᴴ D).PosSemidef) (v : n → K) (hv : P *ᵥ v = 0) : Cᴴ *ᵥ v = 0 := by
  have hs : star (Sum.elim v (0 : m → K)) = Sum.elim (star v) 0 := by
    ext (i | i) <;> simp
  have h := (hM.dotProduct_mulVec_zero_iff (Sum.elim v 0)).1 (by
    rw [fromBlocks_mulVec, hs, sumElim_dotProduct_sumElim]; simp [hv])
  rw [fromBlocks_mulVec] at h
  have := congrArg (fun f => f ∘ Sum.inr) h
  simpa using this

lemma ker_to_mat {P G : Matrix n n K} {E : Matrix m n K} (hPGP : P * G * P = P)
    (hker : ∀ v, P *ᵥ v = 0 → E *ᵥ v = 0) : E * G * P = E := by
  have h0 : ∀ v, (E * (1 - G * P)) *ᵥ v = 0 := by
    intro v
    rw [← mulVec_mulVec]
    apply hker
    rw [mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, ← Matrix.mul_assoc, hPGP, sub_self,
      zero_mulVec]
  have h1 : E * (1 - G * P) = 0 := by
    ext i j
    have := congr_fun (h0 (Pi.single j 1)) i
    simpa using this
  rw [Matrix.mul_sub, Matrix.mul_one, sub_eq_zero, ← Matrix.mul_assoc] at h1
  exact h1.symm

lemma schur_range {P G : Matrix n n K} {C : Matrix n m K} {D : Matrix m m K}
    (hP : P.IsHermitian) (hG : G.IsHermitian) (hPGP : P * G * P = P)
    (hM : (fromBlocks P C Cᴴ D).PosSemidef) : P * G * C = C := by
  have h := ker_to_mat (E := Cᴴ) hPGP (fun v hv => schur_ker hM v hv)
  have := congrArg conjTranspose h
  simpa [conjTranspose_mul, hP.eq, hG.eq, Matrix.mul_assoc] using this

lemma schur_bwd {P : Matrix n n K} {C : Matrix n m K} {D : Matrix m m K} {G : Matrix n n K}
    (hG : G.IsHermitian) (hPGC : P * G * C = C) (hP : P.PosSemidef)
    (hS : (D - Cᴴ * G * C).PosSemidef) : (fromBlocks P C Cᴴ D).PosSemidef := by
  have h := (psd_blockdiag hP hS).conjTranspose_mul_mul_same
    (fromBlocks (1 : Matrix n n K) (G * C) (0 : Matrix m n K) (1 : Matrix m m K))
  convert h using 1
  rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply]
  have e1 : Cᴴ * G * P = Cᴴ := by
    have := congrArg conjTranspose hPGC
    simpa [conjTranspose_mul, hP.1.eq, hG.eq, Matrix.mul_assoc] using this
  have e2 : Cᴴ * G * P * (G * C) = Cᴴ * G * C := by rw [e1]; simp only [Matrix.mul_assoc]
  simp only [conjTranspose_mul, hG.eq, conjTranspose_one, Matrix.one_mul, conjTranspose_zero,
    Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, add_zero, zero_add, ← Matrix.mul_assoc,
    hPGC, e1]
  congr 1
  abel

lemma schur_iff {P : Matrix n n K} {C : Matrix n m K} {D : Matrix m m K} (hP : P.PosSemidef) :
    (fromBlocks P C Cᴴ D).PosSemidef ↔
      (∀ v, P *ᵥ v = 0 → Cᴴ *ᵥ v = 0) ∧ (D - Cᴴ * hermitianInverse P * C).PosSemidef := by
  constructor
  · intro hM
    exact ⟨fun v hv => schur_ker hM v hv, schur_fwd (hinv_herm P) (hinv_pAp P hP.1) hM⟩
  · rintro ⟨hker, hS⟩
    have h := ker_to_mat (E := Cᴴ) (hinv_ApA P hP.1) hker
    have h2 : P * hermitianInverse P * C = C := by
      have := congrArg conjTranspose h
      simpa [conjTranspose_mul, hP.1.eq, (hinv_herm P).eq, Matrix.mul_assoc] using this
    exact schur_bwd (hinv_herm P) h2 hP hS


end schur

section cx
variable {n m l : Type} [Fintype n] [Fintype m] [Fintype l] [DecidableEq n] [DecidableEq m]

lemma cx_map (A : Matrix n m ℝ) : complexify A = A.map Complex.ofRealHom := rfl

lemma cx_mul (A : Matrix n m ℝ) (B : Matrix m l ℝ) :
    complexify (A * B) = complexify A * complexify B := by
  simp only [cx_map, Matrix.map_mul]

lemma cx_add (A B : Matrix n m ℝ) : complexify (A + B) = complexify A + complexify B := by
  ext i j; simp [complexify]

lemma cx_sub (A B : Matrix n m ℝ) : complexify (A - B) = complexify A - complexify B := by
  ext i j; simp [complexify]

lemma cx_neg (A : Matrix n m ℝ) : complexify (-A) = -complexify A := by
  ext i j; simp [complexify]

lemma cx_zero : complexify (0 : Matrix n m ℝ) = 0 := by
  ext i j; simp [complexify]

lemma cxT1 (A : Matrix n m ℝ) : (complexify Aᵀ)ᴴ = complexify A := by
  ext i j; simp [complexify]

lemma cxT2 (A : Matrix n m ℝ) : (complexify A)ᴴ = complexify Aᵀ := by
  ext i j; simp [complexify]

lemma cx_inj {A B : Matrix n m ℝ} (h : complexify A = complexify B) : A = B := by
  ext i j
  have := congr_fun (congr_fun h i) j
  simpa [complexify] using this

lemma cx_fromBlocks (A : Matrix n n ℝ) (B : Matrix n m ℝ) (C : Matrix m n ℝ) (D : Matrix m m ℝ) :
    complexify (fromBlocks A B C D) =
      fromBlocks (complexify A) (complexify B) (complexify C) (complexify D) := by
  ext (i | i) (j | j) <;> simp [complexify]

lemma cx_psd {A : Matrix n n ℝ} (h : A.PosSemidef) : (complexify A).PosSemidef := by
  obtain ⟨B, rfl⟩ := psd_factor h
  rw [cx_mul, conjTranspose_eq_transpose_of_trivial, ← cxT2]
  exact posSemidef_conjTranspose_mul_self _

/-- real block representation of a complex matrix -/
def rblk (Z : Matrix n n ℂ) : Matrix (n ⊕ n) (n ⊕ n) ℝ :=
  fromBlocks (Z.map Complex.re) (Z.map Complex.im) (-(Z.map Complex.im)) (Z.map Complex.re)

lemma rblk_mul (W : Matrix n n ℂ) : rblk (Wᴴ * W) = (rblk W)ᵀ * rblk W := by
  simp only [rblk, fromBlocks_transpose, fromBlocks_multiply]
  congr 1 <;> ext i j <;>
    simp [Matrix.mul_apply, Finset.sum_add_distrib, Finset.sum_neg_distrib, sub_eq_add_neg] <;>
    try ring

lemma rblk_psd {Z : Matrix n n ℂ} (h : Z.PosSemidef) : (rblk Z).PosSemidef := by
  obtain ⟨W, rfl⟩ := psd_factor h
  rw [rblk_mul, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self _

lemma psd_of_cx {A : Matrix n n ℝ} (h : (complexify A).PosSemidef) : A.PosSemidef := by
  have := psd_block11 (rblk_psd h)
  have e : (complexify A).map Complex.re = A := by ext i j; simp [complexify]
  rw [e] at this
  exact this

lemma cx_re_im (X : Matrix n m ℂ) :
    complexify (X.map Complex.re) + Complex.I • complexify (X.map Complex.im) = X := by
  ext i j
  simp only [complexify, Matrix.add_apply, Matrix.smul_apply, Matrix.map_apply, smul_eq_mul]
  rw [mul_comm]; exact Complex.re_add_im _

lemma psd_of_rblk {Z : Matrix n n ℂ} (h : (rblk Z).PosSemidef) : Z.PosSemidef := by
  have h1 := cx_psd h
  rw [rblk, cx_fromBlocks] at h1
  have h2 := h1.conjTranspose_mul_mul_same
    (fromRows ((-Complex.I) • (1 : Matrix n n ℂ)) (1 : Matrix n n ℂ))
  have h3 := h2.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
  convert h3 using 1
  rw [conjTranspose_fromRows_eq_fromCols_conjTranspose, Matrix.mul_assoc, fromBlocks_mul_fromRows,
    fromCols_mul_fromRows]
  conv_lhs => rw [← cx_re_im Z]
  ext i j
  simp [cx_neg, Matrix.add_apply, Matrix.smul_apply, Matrix.mul_apply, Matrix.one_apply,
    Finset.sum_add_distrib]
  ring_nf
  simp
  ring

lemma herm_im_T {X : Matrix n n ℂ} (h : X.IsHermitian) :
    (X.map Complex.im)ᵀ = -(X.map Complex.im) := by
  ext i j
  have := congrArg Complex.im (h.apply i j)
  simp only [Matrix.transpose_apply, Matrix.map_apply, Matrix.neg_apply]
  rw [← this]; simp

lemma herm_re_T {X : Matrix n n ℂ} (h : X.IsHermitian) :
    (X.map Complex.re)ᵀ = X.map Complex.re := by
  ext i j
  have := congrArg Complex.re (h.apply i j)
  simp only [Matrix.transpose_apply, Matrix.map_apply]
  rw [← this]; simp

end cx

section extra
variable {I : Type} [Fintype I] [DecidableEq I]

lemma hinv_psd {K : Type} [RCLike K] {P : Matrix I I K} (hP : P.PosSemidef) :
    (hermitianInverse P).PosSemidef := by
  have h := hP.conjTranspose_mul_mul_same (hermitianInverse P)
  rw [(hinv_herm P).eq, hinv_pAp P hP.1] at h
  exact h

lemma psd_two {M : Matrix I I ℝ} (h : M.PosSemidef) (p q : I) :
    M p q ^ 2 ≤ M p p * M q q := by
  have h2 := (h.submatrix ![p, q]).det_nonneg
  rw [det_fin_two] at h2
  have hs : M q p = M p q := by
    have := h.1.apply p q
    simpa using this
  simp only [submatrix_apply, Matrix.cons_val_zero, Matrix.cons_val_one] at h2
  rw [hs] at h2
  nlinarith

lemma rblk_entry {X : Matrix I I ℂ} (hX : X.PosSemidef) (i j : I) :
    (X.map Complex.im) i j ^ 2 ≤ (X.map Complex.re) i i * (X.map Complex.re) j j := by
  have := psd_two (rblk_psd hX) (Sum.inl i) (Sum.inr j)
  simpa [rblk] using this

lemma re_diag_nonneg {X : Matrix I I ℂ} (hX : X.PosSemidef) (i : I) :
    0 ≤ (X.map Complex.re) i i := by
  have := (rblk_psd hX).diag_nonneg (i := Sum.inl i)
  simpa [rblk] using this

lemma opnorm_le_trace (R Im : Matrix I I ℝ) (hR : ∀ i, 0 ≤ R i i)
    (h : ∀ i j, Im i j ^ 2 ≤ R i i * R j j) :
    ‖(Matrix.toEuclideanLin (-Im)).toContinuousLinearMap‖ ≤ R.trace := by
  have htr : 0 ≤ R.trace := Finset.sum_nonneg fun i _ => hR i
  refine ContinuousLinearMap.opNorm_le_bound _ htr fun b => ?_
  have hT : ∀ i, ((Matrix.toEuclideanLin (-Im)).toContinuousLinearMap b) i
      = ∑ j, (-Im) i j * b j := fun i => rfl
  have hsq : ‖(Matrix.toEuclideanLin (-Im)).toContinuousLinearMap b‖ ^ 2 ≤ (R.trace * ‖b‖) ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, mul_pow, EuclideanSpace.real_norm_sq_eq b]
    calc ∑ i, ((Matrix.toEuclideanLin (-Im)).toContinuousLinearMap b) i ^ 2
        ≤ ∑ i, (R i i * R.trace) * ∑ j, b j ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          rw [hT]
          refine (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j => (-Im) i j) b).trans ?_
          refine mul_le_mul_of_nonneg_right ?_ (Finset.sum_nonneg fun j _ => sq_nonneg _)
          rw [Matrix.trace, Finset.mul_sum]
          refine Finset.sum_le_sum fun j _ => ?_
          simpa using h i j
      _ = R.trace ^ 2 * ∑ j, b j ^ 2 := by
          rw [← Finset.sum_mul, ← Finset.sum_mul]
          simp only [Matrix.trace, Matrix.diag_apply]
          ring
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg htr (norm_nonneg _))).1 hsq

lemma traceNorm_psd {A : Matrix I I ℝ} (hA : A.PosSemidef) :
    QAlgorithms.traceNorm (complexify A) = A.trace := by
  have hM := cx_psd hA
  set M := complexify A with hMdef
  have hsa : IsSelfAdjoint M := hM.1
  have e1 : Mᴴ * M = cfc (fun t : ℝ => t * t) M := by
    rw [hM.1.eq, cfc_mul (fun t : ℝ => t) (fun t : ℝ => t) M (cont_spec M _) (cont_spec M _),
      cfc_id' ℝ M]
  have e2 : cfc Real.sqrt (cfc (fun t : ℝ => t * t) M) = M := by
    rw [← cfc_comp Real.sqrt (fun t : ℝ => t * t) M hsa Real.continuous_sqrt.continuousOn
      (cont_spec M _)]
    have : cfc (Real.sqrt ∘ fun t : ℝ => t * t) M = cfc (fun t : ℝ => t) M := by
      apply cfc_congr
      intro t ht
      have h0 : 0 ≤ t := by
        open scoped MatrixOrder in
        exact spectrum_nonneg_of_nonneg hM.nonneg ht
      simp [Real.sqrt_mul_self h0]
    rw [this, cfc_id' ℝ M]
  unfold QAlgorithms.traceNorm
  rw [e1, e2, hMdef]
  simp [Matrix.trace, complexify]

end extra

end H22

attribute [local instance] Classical.propDecidable Classical.decEq

namespace H22

open Matrix
open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Intakenext100.P68
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)

lemma dom_blocks {n m : ℕ} (g : CovarianceBlocks n m) (U : Cov n) (V : Cov m) :
    covarianceBlockMatrix g - realCovarianceSum U V =
      fromBlocks (g.A - U) g.C g.Cᵀ (g.B - V) := by
  ext (i | i) (j | j) <;> simp [covarianceBlockMatrix, realCovarianceSum]

lemma phys_blocks {n m : ℕ} (g : CovarianceBlocks n m) :
    complexify (covarianceBlockMatrix g) -
      Complex.I • complexify (realCovarianceSum (interleavedJ n) (interleavedJ m)) =
    fromBlocks (complexify g.A - Complex.I • complexify (interleavedJ n)) (complexify g.C)
      (complexify g.Cᵀ) (complexify g.B - Complex.I • complexify (interleavedJ m)) := by
  ext (i | i) (j | j) <;> simp [covarianceBlockMatrix, realCovarianceSum, complexify]

lemma phys_sym {n m : ℕ} {g : CovarianceBlocks n m} (hg : IsPhysicalCovariance g) :
    g.Aᵀ = g.A ∧ g.Bᵀ = g.B := by
  have h := hg.1
  rw [covarianceBlockMatrix, fromBlocks_transpose, fromBlocks_inj] at h
  exact ⟨h.1, h.2.2.2⟩

lemma updateX_herm {n m : ℕ} (g : CovarianceBlocks n m) : (updateX g).IsHermitian := by
  unfold updateX
  rw [IsHermitian, conjTranspose_mul, conjTranspose_mul, cxT1, cxT2, (hinv_herm _).eq,
    Matrix.mul_assoc]

lemma step_pos {n m : ℕ} {g : CovarianceBlocks n m} (hg : IsPhysicalCovariance g) :
    covarianceStep g =
      { A := g.A - (updateX g).map Complex.re
        B := g.A - (updateX g).map Complex.re
        C := -(updateX g).map Complex.im } := by
  simp only [covarianceStep, if_pos hg]

lemma step_neg {n m : ℕ} {g : CovarianceBlocks n m} (hg : ¬ IsPhysicalCovariance g) :
    covarianceStep g = { A := 0, B := 0, C := 0 } := by
  simp only [covarianceStep, if_neg hg]

lemma step_struct {n m : ℕ} (g : CovarianceBlocks n m) :
    (covarianceStep g).B = (covarianceStep g).A ∧
      (covarianceStep g).Cᵀ = -(covarianceStep g).C ∧
      (covarianceStep g).Aᵀ = (covarianceStep g).A := by
  by_cases hg : IsPhysicalCovariance g
  · rw [step_pos hg]
    refine ⟨rfl, ?_, ?_⟩
    · simp only [transpose_neg, herm_im_T (updateX_herm g)]
    · simp only [transpose_sub, herm_re_T (updateX_herm g), (phys_sym hg).1]
  · rw [step_neg hg]; simp

lemma step_dom_eq {n m : ℕ} {g : CovarianceBlocks n m} (hg : IsPhysicalCovariance g)
    (U : Cov n) :
    covarianceBlockMatrix (covarianceStep g) - realCovarianceSum U U =
      rblk (complexify (g.A - U) - updateX g) := by
  rw [dom_blocks, step_pos hg, rblk]
  simp only [transpose_neg, herm_im_T (updateX_herm g), neg_neg]
  congr 1 <;> ext i j <;> simp [complexify] <;> ring

lemma fwd_core {n m : ℕ} (g : CovarianceBlocks n m) (hg : IsPhysicalCovariance g)
    (U : Cov n) (V : Cov m) (hV : IsCM V) (hd : DominatesLocalCovariances g U V) :
    DominatesLocalCovariances (covarianceStep g) U U := by
  unfold DominatesLocalCovariances at hd ⊢
  rw [dom_blocks] at hd
  rw [step_dom_eq hg]
  apply rblk_psd
  have h1 := cx_psd hd
  rw [cx_fromBlocks] at h1
  have h2 := h1.add (psd_blockdiag (A := (0 : Matrix (QuadratureIndex n) (QuadratureIndex n) ℂ))
    PosSemidef.zero hV.2)
  rw [fromBlocks_add] at h2
  simp only [add_zero, cx_sub, sub_add_sub_cancel] at h2
  have h3 : (fromBlocks (complexify g.B - Complex.I • complexify (interleavedJ m))
      (complexify g.Cᵀ) (complexify g.Cᵀ)ᴴ (complexify (g.A - U))).PosSemidef := by
    rw [cxT1, cx_sub]
    exact psd_swap h2
  have hP := (psd_block11 h3).1
  have h4 := schur_fwd (hinv_herm _) (hinv_pAp _ hP) h3
  rw [cxT1] at h4
  exact h4

lemma bwd_core {n m : ℕ} (g : CovarianceBlocks n m) (hg : IsPhysicalCovariance g)
    (U : Cov n) (hd : DominatesLocalCovariances (covarianceStep g) U U) :
    IsCM (secondWitness g U) ∧ DominatesLocalCovariances g U (secondWitness g U) := by
  unfold DominatesLocalCovariances at hd
  rw [step_dom_eq hg] at hd
  have hZ := psd_of_rblk hd
  have hph := hg.2
  rw [phys_blocks] at hph
  have hsw := psd_swap hph
  rw [← cxT1 g.C] at hsw
  have hPm := psd_block11 hsw
  have hrange := schur_range hPm.1 (hinv_herm _) (hinv_ApA _ hPm.1) hsw
  have hN := schur_bwd (D := complexify (g.A - U)) (hinv_herm _) hrange hPm
    (by rw [cxT1]; exact hZ)
  have hN' := psd_swap hN
  rw [cxT1] at hN'
  have hN'' : (fromBlocks (complexify (g.A - U)) (complexify g.C) (complexify g.C)ᴴ
      (complexify g.B - Complex.I • complexify (interleavedJ m))).PosSemidef := by
    rw [cxT2]; exact hN'
  have hAUc := psd_block11 hN''
  have hAU : (g.A - U).PosSemidef := psd_of_cx hAUc
  have hGr := hinv_herm (g.A - U)
  have hGrT : (hermitianInverse (g.A - U))ᵀ = hermitianInverse (g.A - U) := by
    rw [← conjTranspose_eq_transpose_of_trivial]; exact hGr.eq
  have hG' : (complexify (hermitianInverse (g.A - U))).IsHermitian := by
    rw [IsHermitian, cxT2, hGrT]
  have hGPG : complexify (hermitianInverse (g.A - U)) * complexify (g.A - U) *
      complexify (hermitianInverse (g.A - U)) = complexify (hermitianInverse (g.A - U)) := by
    rw [← cx_mul, ← cx_mul, hinv_pAp _ hAU.1]
  have hPGP : complexify (g.A - U) * complexify (hermitianInverse (g.A - U)) *
      complexify (g.A - U) = complexify (g.A - U) := by
    rw [← cx_mul, ← cx_mul, hinv_ApA _ hAU.1]
  have hS2 := schur_fwd hG' hGPG hN''
  have hr := schur_range hAUc.1 hG' hPGP hN''
  rw [← cx_mul, ← cx_mul] at hr
  have hr' := cx_inj hr
  obtain ⟨hAT, hBT⟩ := phys_sym hg
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · unfold secondWitness
    simp only [transpose_sub, transpose_mul, transpose_transpose, hBT, hGrT, Matrix.mul_assoc]
  · unfold Uncertainty secondWitness
    have e : complexify (g.B - g.Cᵀ * hermitianInverse (g.A - U) * g.C) -
        Complex.I • complexify (interleavedJ m) =
        (complexify g.B - Complex.I • complexify (interleavedJ m)) -
          (complexify g.C)ᴴ * complexify (hermitianInverse (g.A - U)) * complexify g.C := by
      rw [cx_sub, cx_mul, cx_mul, cxT2]
      abel
    rw [e]; exact hS2
  · unfold DominatesLocalCovariances
    rw [dom_blocks]
    have h0 : (g.Cᵀ * hermitianInverse (g.A - U) * g.C - g.Cᴴ * hermitianInverse (g.A - U) * g.C).PosSemidef := by
      rw [conjTranspose_eq_transpose_of_trivial, sub_self]; exact PosSemidef.zero
    have := schur_bwd hGr hr' hAU h0
    rw [conjTranspose_eq_transpose_of_trivial] at this
    have e : g.B - secondWitness g U = g.Cᵀ * hermitianInverse (g.A - U) * g.C := by
      unfold secondWitness; abel
    rw [e]; exact this

lemma phys_of_dom {n m : ℕ} (h : CovarianceBlocks n m) (hA : h.Aᵀ = h.A) (hB : h.Bᵀ = h.B)
    (U : Cov n) (V : Cov m) (hU : IsCM U) (hV : IsCM V)
    (hd : DominatesLocalCovariances h U V) : IsPhysicalCovariance h := by
  refine ⟨?_, ?_⟩
  · rw [covarianceBlockMatrix, fromBlocks_transpose, hA, hB, transpose_transpose]
  · rw [phys_blocks]
    unfold DominatesLocalCovariances at hd
    rw [dom_blocks] at hd
    have := (cx_psd hd).add (psd_blockdiag hU.2 hV.2)
    rw [cx_fromBlocks, fromBlocks_add] at this
    convert this using 2 <;> simp [cx_sub]

lemma J_ne {n : ℕ} (hn : 0 < n) :
    ¬ (-(Complex.I • complexify (interleavedJ n))).PosSemidef := by
  intro h
  have ht : (-(Complex.I • complexify (interleavedJ n))).trace = 0 := by
    simp [Matrix.trace, complexify, interleavedJ]
  have h0 := h.trace_eq_zero_iff.1 ht
  have := congr_fun (congr_fun h0 (⟨0, hn⟩, 0)) (⟨0, hn⟩, 1)
  simp [complexify, interleavedJ] at this

lemma nonphys {n m : ℕ} (hn : 0 < n) (U : Cov n) (V : Cov m) (hU : IsCM U) :
    ¬ DominatesLocalCovariances ({ A := 0, B := 0, C := 0 } : CovarianceBlocks n m) U V := by
  intro hd
  unfold DominatesLocalCovariances at hd
  rw [dom_blocks] at hd
  have h1 := cx_psd (psd_block11 hd)
  have h2 := h1.add hU.2
  apply J_ne hn
  have e : -(Complex.I • complexify (interleavedJ n)) =
      complexify ((0 : Cov n) - U) + (complexify U - Complex.I • complexify (interleavedJ n)) := by
    rw [cx_sub, cx_zero]; abel
  rw [e]; exact h2

lemma step_phys_of_dom {n m : ℕ} (hn : 0 < n) (g : CovarianceBlocks n m) (U : Cov n) (V : Cov n)
    (hU : IsCM U) (hd : DominatesLocalCovariances (covarianceStep g) U V) :
    IsPhysicalCovariance g := by
  by_contra hg
  rw [step_neg hg] at hd
  exact nonphys hn U V hU hd

lemma avg_core {n : ℕ} (h : CovarianceBlocks n n) (hB : h.B = h.A) (hC : h.Cᵀ = -h.C)
    (U V : Cov n) (hU : IsCM U) (hV : IsCM V) (hd : DominatesLocalCovariances h U V) :
    IsCM ((1 / 2 : ℝ) • (U + V)) ∧
      DominatesLocalCovariances h ((1 / 2 : ℝ) • (U + V)) ((1 / 2 : ℝ) • (U + V)) := by
  constructor
  · refine ⟨?_, ?_⟩
    · simp only [transpose_smul, transpose_add, hU.1, hV.1]
    · unfold Uncertainty
      have := (hU.2.add hV.2).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      convert this using 1
      ext i j
      simp [complexify]
      ring
  · unfold DominatesLocalCovariances at hd ⊢
    rw [dom_blocks] at hd ⊢
    have h2 := (psd_swap hd).conjTranspose_mul_mul_same
      (fromBlocks (1 : Cov n) 0 0 (-1 : Cov n))
    rw [fromBlocks_conjTranspose, fromBlocks_multiply, fromBlocks_multiply] at h2
    have h3 := (hd.add h2).smul (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    convert h3 using 1
    rw [fromBlocks_add, fromBlocks_smul]
    simp only [hB, hC]
    congr 1 <;> ext i j <;> simp <;> ring

end H22

namespace H22

open Matrix
open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Intakenext100.P68
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)

lemma tail_struct {n m : ℕ} (g : CovarianceBlocks n m) (k : ℕ) :
    (tail g k).B = (tail g k).A ∧ (tail g k).Cᵀ = -(tail g k).C ∧
      (tail g k).Aᵀ = (tail g k).A := by
  cases k with
  | zero => exact step_struct g
  | succ k => exact step_struct (tail g k)

lemma tail_fwd {n m : ℕ} (g : CovarianceBlocks n m) (k : ℕ) (U V : Cov n) (hU : IsCM U)
    (hV : IsCM V) (hd : DominatesLocalCovariances (tail g k) U V) :
    DominatesLocalCovariances (tail g (k + 1)) U U := by
  have hs := tail_struct g k
  have hp : IsPhysicalCovariance (tail g k) :=
    phys_of_dom _ hs.2.2 (by rw [hs.1]; exact hs.2.2) U V hU hV hd
  exact fwd_core (tail g k) hp U V hV hd

lemma tail_bwd {n m : ℕ} (hn : 0 < n) (g : CovarianceBlocks n m) (k : ℕ) (U : Cov n)
    (hU : IsCM U) (hd : DominatesLocalCovariances (tail g (k + 1)) U U) :
    IsCM (secondWitness (tail g k) U) ∧
      DominatesLocalCovariances (tail g k) U (secondWitness (tail g k) U) := by
  have hp := step_phys_of_dom hn (tail g k) U U hU hd
  exact bwd_core _ hp U hd

lemma sym_core {n m : ℕ} (hn : 0 < n) (g : CovarianceBlocks n m) (k : ℕ) (U : Cov n)
    (hU : IsCM U) (hd : DominatesLocalCovariances (tail g (k + 1)) U U) :
    IsCM (averageWitness (tail g k) U) ∧
      DominatesLocalCovariances (tail g k) (averageWitness (tail g k) U)
        (averageWitness (tail g k) U) := by
  obtain ⟨hV, hd'⟩ := tail_bwd hn g k U hU hd
  have hs := tail_struct g k
  exact avg_core _ hs.1 hs.2.1 U _ hU hV hd'

lemma opnorm_block {n : ℕ} (C : Cov n) :
    (fromBlocks (euclideanOpNorm C • (1 : Cov n)) C Cᵀ
      (euclideanOpNorm C • (1 : Cov n))).PosSemidef := by
  refine PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · rw [IsHermitian, fromBlocks_conjTranspose]
    simp [conjTranspose_eq_transpose_of_trivial]
  · intro x
    obtain ⟨a, b, rfl⟩ : ∃ a b, x = Sum.elim a b :=
      ⟨x ∘ Sum.inl, x ∘ Sum.inr, (Sum.elim_comp_inl_inr x).symm⟩
    rw [star_trivial, fromBlocks_mulVec, sumElim_dotProduct_sumElim]
    simp only [dotProduct_add, smul_mulVec, one_mulVec, dotProduct_smul, smul_eq_mul,
      Sum.elim_comp_inl, Sum.elim_comp_inr]
    have e1 : b ⬝ᵥ Cᵀ *ᵥ a = a ⬝ᵥ C *ᵥ b := by
      rw [mulVec_transpose, dotProduct_comm, ← dotProduct_mulVec]
    rw [e1]
    set T := (Matrix.toEuclideanLin C).toContinuousLinearMap with hT
    have hc : euclideanOpNorm C = ‖T‖ := rfl
    set a' : EuclideanSpace ℝ (QuadratureIndex n) := WithLp.toLp 2 a with ha'
    set b' : EuclideanSpace ℝ (QuadratureIndex n) := WithLp.toLp 2 b with hb'
    have hi : |inner ℝ a' (T b')| ≤ ‖a'‖ * (‖T‖ * ‖b'‖) :=
      (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (T.le_opNorm b') (norm_nonneg _))
    have ha : a ⬝ᵥ a = ‖a'‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; rfl
    have hb : b ⬝ᵥ b = ‖b'‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq]; rfl
    have hab : a ⬝ᵥ C *ᵥ b = inner ℝ a' (T b') := by
      rw [dotProduct_comm]; rfl
    rw [ha, hb, hab, hc]
    have h1 := abs_le.1 hi
    nlinarith [mul_nonneg (norm_nonneg T) (sq_nonneg (‖a'‖ - ‖b'‖)), h1.1, norm_nonneg a',
      norm_nonneg b', norm_nonneg T]

lemma lower_dom {n : ℕ} (h : CovarianceBlocks n n) (hB : h.B = h.A) :
    DominatesLocalCovariances h (lowerWitness h) (lowerWitness h) := by
  unfold DominatesLocalCovariances
  rw [dom_blocks, hB]
  have e : h.A - lowerWitness h = euclideanOpNorm h.C • (1 : Cov n) := by
    unfold lowerWitness; abel
  rw [e]
  exact opnorm_block h.C

lemma recover_core {n m : ℕ} (hn : 0 < n) (g : CovarianceBlocks n m) :
    ∀ (k : ℕ) (U : Cov n), IsCM U → DominatesLocalCovariances (tail g k) U U →
      IsCM (recoverFirst g k U) ∧
        DominatesLocalCovariances (covarianceStep g) (recoverFirst g k U) (recoverFirst g k U) := by
  intro k
  induction k with
  | zero => intro U hU hd; exact ⟨hU, hd⟩
  | succ k ih =>
    intro U hU hd
    obtain ⟨h1, h2⟩ := sym_core hn g k U hU hd
    exact ih _ h1 h2

lemma recon_core {n m : ℕ} (hn : 0 < n) (g : CovarianceBlocks n m)
    (hg : IsPhysicalCovariance g) (k : ℕ)
    (hstop : Uncertainty (lowerWitness (tail g k))) :
    IsCM (recoverFirst g k (lowerWitness (tail g k))) ∧
    IsCM (secondWitness g (recoverFirst g k (lowerWitness (tail g k)))) ∧
    DominatesLocalCovariances g (recoverFirst g k (lowerWitness (tail g k)))
      (secondWitness g (recoverFirst g k (lowerWitness (tail g k)))) := by
  have hs := tail_struct g k
  have hL : IsCM (lowerWitness (tail g k)) := by
    refine ⟨?_, hstop⟩
    unfold lowerWitness
    simp only [transpose_sub, transpose_smul, transpose_one, hs.2.2]
  obtain ⟨h1, h2⟩ := recover_core hn g k _ hL (lower_dom _ hs.1)
  obtain ⟨h3, h4⟩ := bwd_core g hg _ h2
  exact ⟨h1, h3, h4⟩

end H22

namespace H22

open Matrix
open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)
open QAlgorithms.Papers.Independent.Intakenext100.P68
open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)
open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)

lemma uncert_psd {n : ℕ} {W : Cov n}
    (h : (complexify W - Complex.I • complexify (interleavedJ n)).PosSemidef) :
    W.PosSemidef := by
  have := psd_block11 (rblk_psd h)
  have e : (complexify W - Complex.I • complexify (interleavedJ n)).map Complex.re = W := by
    ext i j; simp [complexify]
  rw [e] at this
  exact this

lemma cm_trace {n : ℕ} {W : Cov n}
    (h : (complexify W - Complex.I • complexify (interleavedJ n)).PosSemidef) :
    2 * (n : ℝ) ≤ W.trace := by
  have key : ∀ i : Fin n, 2 ≤ W (i, 0) (i, 0) + W (i, 1) (i, 1) := by
    intro i
    have hW := uncert_psd h
    have h0 := hW.diag_nonneg (i := (i, 0))
    have h1 := hW.diag_nonneg (i := (i, 1))
    have h2 := (h.submatrix ![((i, 0) : QuadratureIndex n), (i, 1)]).det_nonneg
    rw [det_fin_two] at h2
    simp [complexify, interleavedJ] at h2
    have h2' := sub_nonneg.2 h2
    have h3 := (Complex.nonneg_iff.1 h2').1
    have h4 := (Complex.nonneg_iff.1 h2').2
    simp at h3 h4
    by_contra hc
    push_neg at hc
    have h5 : W (i, 1) (i, 0) = W (i, 0) (i, 1) := by linarith
    rw [h5] at h3
    nlinarith [sq_nonneg (W (i, 0) (i, 0) - W (i, 1) (i, 1)), sq_nonneg (W (i, 0) (i, 1)),
      mul_pos (sub_pos.2 hc) (by linarith : (0 : ℝ) < 2 + (W (i, 0) (i, 0) + W (i, 1) (i, 1)))]
  rw [Matrix.trace, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, Matrix.diag_apply]
  calc 2 * (n : ℝ) = ∑ _i : Fin n, (2 : ℝ) := by simp [mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => key i

lemma updateX_psd {n m : ℕ} {g : CovarianceBlocks n m} (hg : IsPhysicalCovariance g) :
    (updateX g).PosSemidef := by
  have hph := hg.2
  rw [phys_blocks] at hph
  have hP := hinv_psd (psd_block22 hph)
  have := hP.conjTranspose_mul_mul_same (complexify g.Cᵀ)
  rw [cxT1] at this
  exact this

lemma step_norm {n m : ℕ} {g : CovarianceBlocks n m} (hg : IsPhysicalCovariance g) :
    euclideanOpNorm (covarianceStep g).C ≤ g.A.trace - (covarianceStep g).A.trace := by
  have hX := updateX_psd hg
  rw [step_pos hg]
  simp only [trace_sub, sub_sub_cancel]
  unfold euclideanOpNorm
  exact opnorm_le_trace _ _ (re_diag_nonneg hX) (rblk_entry hX)

lemma lower_uncert {n : ℕ} (h : CovarianceBlocks n n) (U : Cov n) (epsilon : ℝ)
    (hAU : (h.A - U).PosSemidef)
    (hmargin : (complexify U - Complex.I • complexify (interleavedJ n) -
      (epsilon : ℂ) • (1 : Matrix (QuadratureIndex n) (QuadratureIndex n) ℂ)).PosSemidef)
    (hc : euclideanOpNorm h.C ≤ epsilon) : Uncertainty (lowerWitness h) := by
  unfold Uncertainty
  have h1 := ((cx_psd hAU).add hmargin).add
    ((PosSemidef.one (n := QuadratureIndex n) (R := ℂ)).smul (sub_nonneg.2 hc))
  convert h1 using 1
  ext i j
  by_cases hij : i = j
  · subst hij
    simp [complexify, lowerWitness]
    try ring
  · simp [complexify, lowerWitness, hij]
    try ring

lemma margin_stop {n m : ℕ} (hn : 0 < n)
    (g : CovarianceBlocks n m) (hg : IsPhysicalCovariance g) (U : Cov n) (V : Cov m)
    (hU : IsCM U) (hV : IsCM V) (hdom : DominatesLocalCovariances g U V)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hmargin : (complexify U - Complex.I • complexify (interleavedJ n) -
      (epsilon : ℂ) • (1 : Matrix (QuadratureIndex n) (QuadratureIndex n) ℂ)).PosSemidef) :
    ∃ k : ℕ, ((k + 1 : ℕ) : ℝ) <
      (QAlgorithms.traceNorm (complexify g.A) - 2 * (n : ℝ)) / epsilon + 1 ∧
      Uncertainty (lowerWitness (tail g k)) := by
  -- all iterates dominate (U,U)
  have hT : ∀ k, DominatesLocalCovariances (tail g k) U U := by
    intro k
    induction k with
    | zero => exact fwd_core g hg U V hV hdom
    | succ k ih => exact tail_fwd g k U U hU hU ih
  have hTp : ∀ k, IsPhysicalCovariance (tail g k) := by
    intro k
    have hs := tail_struct g k
    exact phys_of_dom _ hs.2.2 (by rw [hs.1]; exact hs.2.2) U U hU hU (hT k)
  have hAU0 : (g.A - U).PosSemidef := by
    have := hdom; unfold DominatesLocalCovariances at this
    rw [dom_blocks] at this; exact psd_block11 this
  have hAUk : ∀ k, ((tail g k).A - U).PosSemidef := by
    intro k
    have := hT k; unfold DominatesLocalCovariances at this
    rw [dom_blocks] at this; exact psd_block11 this
  -- trace of U
  have hUtr : 2 * (n : ℝ) + 2 * n * epsilon ≤ U.trace := by
    have hm' : (complexify (U - epsilon • (1 : Cov n)) -
        Complex.I • complexify (interleavedJ n)).PosSemidef := by
      convert hmargin using 1
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [complexify]
        ring
      · simp [complexify, hij]
    have := cm_trace hm'
    rw [trace_sub, trace_smul, trace_one] at this
    simp at this
    linarith
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hUtr' : 2 * (n : ℝ) < U.trace := by nlinarith
  let a : ℕ → ℝ := fun k => Nat.casesOn k g.A.trace (fun j => (tail g j).A.trace)
  let c : ℕ → ℝ := fun k => euclideanOpNorm (tail g k).C
  have ha_lb : ∀ k, U.trace ≤ a k := by
    intro k
    cases k with
    | zero => have := hAU0.trace_nonneg; rw [trace_sub] at this; show U.trace ≤ g.A.trace; linarith
    | succ j =>
      have := (hAUk j).trace_nonneg; rw [trace_sub] at this
      show U.trace ≤ (tail g j).A.trace; linarith
  have hstep : ∀ k, c k ≤ a k - a (k + 1) := by
    intro k
    cases k with
    | zero => exact step_norm hg
    | succ j => exact step_norm (hTp j)
  have hA0 : g.A.PosSemidef := by
    have := hAU0.add (uncert_psd hU.2)
    simpa using this
  rw [traceNorm_psd hA0]
  by_contra hne
  push_neg at hne
  have hbig : ∀ k, ((k + 1 : ℕ) : ℝ) < (g.A.trace - 2 * (n : ℝ)) / epsilon + 1 →
      epsilon < c k := by
    intro k hk
    by_contra hle
    push_neg at hle
    exact hne k hk (lower_uncert _ U epsilon (hAUk k) hmargin hle)
  set b := (g.A.trace - 2 * (n : ℝ)) / epsilon with hb
  have hsum : ∀ K : ℕ, (∀ j, j < K → epsilon < c j) → (K : ℝ) * epsilon ≤ a 0 - a K := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ K ih =>
      intro hK
      have h1 := ih (fun j hj => hK j (Nat.lt_succ_of_lt hj))
      have h2 := hK K (Nat.lt_succ_self K)
      have h3 := hstep K
      push_cast
      linarith
  have hb0 : 0 ≤ b := by
    apply div_nonneg _ hepsilon.le
    have := ha_lb 0
    have : U.trace ≤ g.A.trace := this
    linarith
  have hK1 := Nat.le_ceil b
  have hK2 := Nat.ceil_lt_add_one hb0
  have hall : ∀ j, j < ⌈b⌉₊ → epsilon < c j := by
    intro j hj
    apply hbig j
    have : ((j + 1 : ℕ) : ℝ) ≤ (⌈b⌉₊ : ℝ) := by exact_mod_cast hj
    linarith
  have h5 := hsum _ hall
  have h6 := ha_lb ⌈b⌉₊
  have h7 : (⌈b⌉₊ : ℝ) * epsilon < g.A.trace - 2 * (n : ℝ) := by
    have : a 0 = g.A.trace := rfl
    linarith
  have h8 : (⌈b⌉₊ : ℝ) < b := by
    rw [hb, lt_div_iff₀ hepsilon]; exact h7
  linarith

end H22

open QAlgorithms.Papers.Independent.Intakenext100.P68

open QAlgorithms.Papers.Independent.Dependency50.P33
  (State PureState IsSeparable IsBarycenter productCoeff)

open QAlgorithms.Papers.Independent.Dependency50.P10 (complexify)

open QAlgorithms.Papers.Independent.Frontier30.P08 (QuadratureIndex)

open QAlgorithms.Papers.Independent.Claimed50.P19 (Cov)

open QAlgorithms.Papers.Independent.Claimed50.P47 (Occupation)

theorem solution {n m : ℕ} (hn : 0 < n) (hm : 0 < m)
    (g : CovarianceBlocks n m) (hg : IsPhysicalCovariance g) (U : Cov n) (V : Cov m)
    (hU : IsCM U) (hV : IsCM V) (hdom : DominatesLocalCovariances g U V)
    (epsilon : ℝ) (hepsilon : 0 < epsilon)
    (hmargin : (complexify U - Complex.I • complexify (interleavedJ n) -
      (epsilon : ℂ) • (1 : Matrix (QuadratureIndex n) (QuadratureIndex n) ℂ)).PosSemidef) :
    ∃ k : ℕ, ((k + 1 : ℕ) : ℝ) <
      (QAlgorithms.traceNorm (complexify g.A) - 2 * (n : ℝ)) / epsilon + 1 ∧
      Uncertainty (lowerWitness (tail g k)) :=
  H22.margin_stop hn g hg U V hU hV hdom epsilon hepsilon hmargin

end
