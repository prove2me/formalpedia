-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intakenext100.P68.singularSchurComplement
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T01:09:13.348001+00:00
-- url     : https://prove2.me/submissions/6b488ab5-f4a6-489b-98a9-be1bc12b1444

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

end H22

open Matrix
open QAlgorithms.Papers.Independent.Intakenext100.P68

attribute [local instance] Classical.propDecidable Classical.decEq

theorem solution {n m : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin m) (Fin m) ℝ)
    (C : Matrix (Fin n) (Fin m) ℝ) (hA : A.PosSemidef) (hB : B.PosSemidef) :
    ((Matrix.fromBlocks A C C.transpose B).PosSemidef ↔
      (∀ v : Fin m → ℝ, B.mulVec v = 0 → C.mulVec v = 0) ∧
      (A - C * hermitianInverse B * C.transpose).PosSemidef) ∧
    ((Matrix.fromBlocks A C C.transpose B).PosSemidef ↔
      (∀ v : Fin n → ℝ, A.mulVec v = 0 → C.transpose.mulVec v = 0) ∧
      (B - C.transpose * hermitianInverse A * C).PosSemidef) := by
  have hT : Cᴴ = Cᵀ := conjTranspose_eq_transpose_of_trivial C
  have hT2 : Cᵀᴴ = C := by rw [conjTranspose_eq_transpose_of_trivial, transpose_transpose]
  constructor
  · have h := H22.schur_iff (C := Cᵀ) (D := A) hB
    rw [hT2] at h
    rw [← h]
    exact ⟨fun h => H22.psd_swap h, fun h => H22.psd_swap h⟩
  · have h := H22.schur_iff (C := C) (D := B) hA
    rw [hT] at h
    exact h

end
