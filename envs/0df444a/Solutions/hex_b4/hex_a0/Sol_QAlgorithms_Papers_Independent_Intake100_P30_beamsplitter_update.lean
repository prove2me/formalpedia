-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P30.beamsplitter_update
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:08:57.940662+00:00
-- url     : https://prove2.me/submissions/698a1c92-3953-4566-844d-e32d9eec739d

import Definitions.hex_bd.hex_12.Def_QAlgorithms_Papers_Independent_Intake100_P30
import Mathlib.Tactic

noncomputable section

open MeasureTheory Filter

open scoped BigOperators ENNReal ComplexOrder Matrix.Norms.Frobenius Topology

open QAlgorithms.Papers.Independent.Dependency50.P10 (Phase complexify sigma)

namespace QAlgorithms.Papers.Independent.Intake100.P30

open QAlgorithms.Papers.Independent.Claimed50.P41
  (Schrodinger gaussianWave IsCenteredGaussianFunction quadratureFunction waveMean waveCovariance displacedFunction IsImplementer)

open Matrix

set_option linter.all false

private lemma cfy_eq_map {a b : Type*} (A : Matrix a b ℝ) : complexify A = A.map (Complex.ofRealHom) := rfl

private lemma cfy_mul {a b c : Type*} [Fintype b] (A : Matrix a b ℝ) (B : Matrix b c ℝ) :
    complexify (A * B) = complexify A * complexify B := by
  simp only [cfy_eq_map]; exact Matrix.map_mul

private lemma cfy_sub {a b : Type*} (A B : Matrix a b ℝ) : complexify (A - B) = complexify A - complexify B := by
  ext i j; simp [complexify]

private lemma cfy_one {a : Type*} [DecidableEq a] : complexify (1 : Matrix a a ℝ) = 1 := by
  ext i j; simp [complexify, Matrix.one_apply]; split <;> simp

private lemma cfy_H {a b : Type*} (A : Matrix a b ℝ) : (complexify A)ᴴ = complexify Aᵀ := by
  ext i j; simp [complexify, Matrix.conjTranspose_apply]

private lemma cfy_T {a b : Type*} (A : Matrix a b ℝ) : (complexify A)ᵀ = complexify Aᵀ := rfl

private lemma sub_H_eq {I : Type*} (Z : Matrix I I ℂ) (hZ : Z.IsSymm) :
    Z - Zᴴ = (2 * Complex.I) • complexify (imagPart Z) := by
  ext i j
  have : Z j i = Z i j := by
    have := congrFun (congrFun hZ i) j; simpa using this
  simp only [Matrix.sub_apply, Matrix.conjTranspose_apply, this, Matrix.smul_apply, complexify, imagPart, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

private lemma form_cfy {I : Type*} [Fintype I] (U : Matrix I I ℝ) (hU : Uᵀ = U) (x : I → ℂ) :
    star x ⬝ᵥ (complexify U) *ᵥ x =
      ((((fun i => (x i).re) ⬝ᵥ U *ᵥ (fun i => (x i).re)) + ((fun i => (x i).im) ⬝ᵥ U *ᵥ (fun i => (x i).im)) : ℝ) : ℂ) := by
  have hs : ∀ i j, U j i = U i j := fun i j => by
    have := congrFun (congrFun hU i) j; simpa using this
  have hc : ∑ i, ∑ j, ((x i).re * U i j * (x j).im - (x i).im * U i j * (x j).re) = 0 := by
    simp only [Finset.sum_sub_distrib]
    rw [sub_eq_zero]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by rw [hs]; ring
  apply Complex.ext
  · simp only [dotProduct, mulVec, Complex.ofReal_re, Complex.re_sum, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [complexify, Complex.mul_re, Complex.mul_im]
  · simp only [dotProduct, mulVec, Complex.ofReal_im, Complex.im_sum, Finset.mul_sum]
    refine Eq.trans ?_ hc
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp [complexify, Complex.mul_re, Complex.mul_im]; ring

private lemma cfy_posDef {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℝ) (hU : U.PosDef) :
    (complexify U).PosDef := by
  have hT : Uᵀ = U := by
    have := hU.isHermitian; rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · unfold Matrix.IsHermitian; rw [cfy_H, hT]
  · intro x hx
    rw [form_cfy U hT, Complex.zero_lt_real]
    have h0 : ∀ y : I → ℝ, 0 ≤ y ⬝ᵥ U *ᵥ y := fun y => by
      have := hU.posSemidef.dotProduct_mulVec_nonneg y; simpa using this
    have h1 : ∀ y : I → ℝ, y ≠ 0 → 0 < y ⬝ᵥ U *ᵥ y := fun y hy => by
      have := hU.dotProduct_mulVec_pos hy; simpa using this
    by_cases hre : (fun i => (x i).re) = 0
    · have him : (fun i => (x i).im) ≠ 0 := by
        intro him; apply hx; funext i
        exact Complex.ext (congrFun hre i) (congrFun him i)
      exact add_pos_of_nonneg_of_pos (h0 _) (h1 _ him)
    · exact add_pos_of_pos_of_nonneg (h1 _ hre) (h0 _)

private lemma posDef_of_cfy {I : Type*} [Fintype I] [DecidableEq I] (U : Matrix I I ℝ) (hU : (complexify U).PosDef) :
    U.PosDef := by
  have hT : Uᵀ = U := by
    have h := hU.isHermitian; rw [Matrix.IsHermitian, cfy_H] at h
    ext i j
    have := congrFun (congrFun h i) j
    exact Complex.ofReal_injective this
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ ?_
  · rw [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial, hT]
  · intro y hy
    have hy' : (fun i => (y i : ℂ)) ≠ 0 := by
      intro h; apply hy; funext i; exact Complex.ofReal_injective (congrFun h i)
    have := hU.dotProduct_mulVec_pos hy'
    rw [form_cfy U hT, Complex.zero_lt_real] at this
    have e0 : (0 : I → ℝ) ⬝ᵥ U *ᵥ (0 : I → ℝ) = 0 := by simp
    have e1 : (fun _ : I => (0:ℝ)) = 0 := rfl
    simp only [Complex.ofReal_re, Complex.ofReal_im, e1, e0, add_zero] at this
    simpa using this

private lemma siegel_key {I : Type*} [Fintype I] [DecidableEq I] (A B C D : Matrix I I ℝ)
    (h1 : Aᵀ*C = Cᵀ*A) (h2 : Bᵀ*D = Dᵀ*B) (h3 : Aᵀ*D - Cᵀ*B = 1) (Z : Matrix I I ℂ) (hZ : ValidGraph Z) :
    IsUnit (complexify A + complexify B * Z).det ∧ ValidGraph (mobius A B C D Z) := by
  set M := complexify A + complexify B * Z with hM
  set N := complexify C + complexify D * Z with hN
  have h3' : Bᵀ*C - Dᵀ*A = -1 := by
    have := congrArg Matrix.transpose h3
    rw [transpose_sub, transpose_mul, transpose_mul, transpose_transpose, transpose_transpose, transpose_one] at this
    rw [← this]; abel
  have e1 : complexify Aᵀ * complexify C = complexify Cᵀ * complexify A := by rw [← cfy_mul, ← cfy_mul, h1]
  have e2 : complexify Bᵀ * complexify D = complexify Dᵀ * complexify B := by rw [← cfy_mul, ← cfy_mul, h2]
  have e3 : complexify Aᵀ * complexify D - complexify Cᵀ * complexify B = 1 := by
    rw [← cfy_mul, ← cfy_mul, ← cfy_sub, h3, cfy_one]
  have e4 : complexify Bᵀ * complexify C - complexify Dᵀ * complexify A = -1 := by
    rw [← cfy_mul, ← cfy_mul, ← cfy_sub, h3']; ext i j; simp [complexify, Matrix.one_apply]; split <;> simp
  have core : ∀ W : Matrix I I ℂ, (complexify Aᵀ + W * complexify Bᵀ) * N - (complexify Cᵀ + W * complexify Dᵀ) * M = Z - W := by
    intro W
    have : (complexify Aᵀ + W * complexify Bᵀ) * N - (complexify Cᵀ + W * complexify Dᵀ) * M
        = (complexify Aᵀ * complexify C - complexify Cᵀ * complexify A)
          + (complexify Aᵀ * complexify D - complexify Cᵀ * complexify B) * Z
          + W * (complexify Bᵀ * complexify C - complexify Dᵀ * complexify A)
          + W * (complexify Bᵀ * complexify D - complexify Dᵀ * complexify B) * Z := by
      rw [hM, hN]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_assoc]
      abel
    rw [this, e1, e2, e3, e4]; simp [sub_eq_add_neg]
  have hZs : Zᵀ = Z := hZ.1
  have hMH : Mᴴ = complexify Aᵀ + Zᴴ * complexify Bᵀ := by
    rw [hM, conjTranspose_add, conjTranspose_mul, cfy_H, cfy_H]
  have hNH : Nᴴ = complexify Cᵀ + Zᴴ * complexify Dᵀ := by
    rw [hN, conjTranspose_add, conjTranspose_mul, cfy_H, cfy_H]
  have hMT : Mᵀ = complexify Aᵀ + Z * complexify Bᵀ := by
    rw [hM, transpose_add, transpose_mul, cfy_T, cfy_T, hZs]
  have hNT : Nᵀ = complexify Cᵀ + Z * complexify Dᵀ := by
    rw [hN, transpose_add, transpose_mul, cfy_T, cfy_T, hZs]
  have idH : Mᴴ * N - Nᴴ * M = (2 * Complex.I) • complexify (imagPart Z) := by
    rw [hMH, hNH, core, sub_H_eq Z hZ.1]
  have idT : Mᵀ * N = Nᵀ * M := by
    rw [← sub_eq_zero, hMT, hNT, core, sub_self]
  have hP := cfy_posDef _ hZ.2
  have hdet : IsUnit M.det := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, hv, hMv⟩ := (Matrix.exists_mulVec_eq_zero_iff).2 h0
    have : star v ⬝ᵥ (Mᴴ * N - Nᴴ * M) *ᵥ v = 0 := by
      rw [sub_mulVec, dotProduct_sub, ← mulVec_mulVec, ← mulVec_mulVec, hMv, mulVec_zero, dotProduct_zero,
        dotProduct_mulVec, ← star_mulVec, hMv, star_zero, zero_dotProduct, sub_zero]
    rw [idH, smul_mulVec, dotProduct_smul, smul_eq_mul] at this
    have h2I : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
    have := (mul_eq_zero.1 this).resolve_left h2I
    have hp := hP.dotProduct_mulVec_pos hv
    rw [this] at hp; exact lt_irrefl _ hp
  refine ⟨hdet, ?_, ?_⟩
  · show (N * M⁻¹)ᵀ = N * M⁻¹
    have hdetT : IsUnit Mᵀ.det := by rwa [det_transpose]
    have : Mᵀ * (N * M⁻¹) = Nᵀ := by
      rw [← Matrix.mul_assoc, idT, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
    rw [transpose_mul, transpose_nonsing_inv]
    rw [← this, ← Matrix.mul_assoc, nonsing_inv_mul _ hdetT, Matrix.one_mul]
  · apply posDef_of_cfy
    have hsym : (mobius A B C D Z).IsSymm := by
      show (N * M⁻¹)ᵀ = N * M⁻¹
      have hdetT : IsUnit Mᵀ.det := by rwa [det_transpose]
      have : Mᵀ * (N * M⁻¹) = Nᵀ := by
        rw [← Matrix.mul_assoc, idT, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
      rw [transpose_mul, transpose_nonsing_inv]
      rw [← this, ← Matrix.mul_assoc, nonsing_inv_mul _ hdetT, Matrix.one_mul]
    have hZ' : mobius A B C D Z = N * M⁻¹ := rfl
    have key : (M⁻¹)ᴴ * (Mᴴ * N - Nᴴ * M) * M⁻¹ = mobius A B C D Z - (mobius A B C D Z)ᴴ := by
      have a1 : (M⁻¹)ᴴ * Mᴴ = 1 := by
        rw [← conjTranspose_mul, mul_nonsing_inv _ hdet, conjTranspose_one]
      rw [hZ', conjTranspose_mul, Matrix.mul_sub, Matrix.sub_mul]
      congr 1
      · rw [← Matrix.mul_assoc, a1, Matrix.one_mul]
      · rw [Matrix.mul_assoc, Matrix.mul_assoc, mul_nonsing_inv _ hdet, Matrix.mul_one]
    rw [idH, sub_H_eq _ hsym, Matrix.mul_smul, Matrix.smul_mul] at key
    have h2I : (2 * Complex.I) ≠ 0 := by simp [Complex.I_ne_zero]
    have key' := (smul_right_injective (Matrix I I ℂ) h2I) key
    rw [← key']
    have hu : IsUnit M⁻¹ := (Matrix.isUnit_iff_isUnit_det _).2 (isUnit_nonsing_inv_det _ hdet)
    exact (Matrix.IsUnit.posDef_star_left_conjugate_iff hu).2 hP

private lemma mobius_eq_of {I : Type*} [Fintype I] [DecidableEq I] (A B C D : Matrix I I ℝ) (Z R : Matrix I I ℂ)
    (hu : IsUnit (complexify A + complexify B * Z).det)
    (h : R * (complexify A + complexify B * Z) = complexify C + complexify D * Z) : mobius A B C D Z = R := by
  unfold mobius
  rw [← h, Matrix.mul_assoc, mul_nonsing_inv _ hu, Matrix.mul_one]

private lemma cfy_zero {a b : Type*} : complexify (0 : Matrix a b ℝ) = 0 := by
  ext i j; simp [complexify]

private lemma loc_core {I J : Type*} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J] (A B C D : Matrix I I ℝ)
    (h1 : Aᵀ*C = Cᵀ*A) (h2 : Bᵀ*D = Dᵀ*B) (h3 : Aᵀ*D - Cᵀ*B = 1)
    (T : Matrix I I ℂ) (R : Matrix J I ℂ) (W : Matrix J J ℂ)
    (hZ : ValidGraph (Matrix.fromBlocks T R.transpose R W)) :
    IsUnit (complexify A + complexify B * T).det ∧
    ValidGraph (graphLocalMobius A B C D (Matrix.fromBlocks T R.transpose R W)) ∧
    graphLocalMobius A B C D (Matrix.fromBlocks T R.transpose R W) =
      Matrix.fromBlocks (mobius A B C D T) ((complexify A + complexify B * T)⁻¹.transpose * R.transpose)
        (R * (complexify A + complexify B * T)⁻¹) (W - R * (complexify A + complexify B * T)⁻¹ * complexify B * R.transpose) := by
  set K := complexify A + complexify B * T with hK
  have hfb : ∀ (a : Matrix I I ℝ) (d : Matrix J J ℝ), complexify (Matrix.fromBlocks a 0 0 d)
      = Matrix.fromBlocks (complexify a) 0 0 (complexify d) := by
    intro a d; ext i j; rcases i with i | i <;> rcases j with j | j <;> simp [complexify]
  have hZ1 := siegel_key (Matrix.fromBlocks A 0 0 (1 : Matrix J J ℝ)) (Matrix.fromBlocks B 0 0 0)
    (Matrix.fromBlocks C 0 0 0) (Matrix.fromBlocks D 0 0 1) (by
      simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero, Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, h1]) (by
      simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero, Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add, h2]) (by
      simp only [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.transpose_zero, Matrix.transpose_one, Matrix.mul_zero, Matrix.zero_mul, Matrix.mul_one, add_zero, zero_add]
      rw [sub_eq_add_neg, Matrix.fromBlocks_neg, Matrix.fromBlocks_add]
      simp only [neg_zero, add_zero, ← sub_eq_add_neg, h3, Matrix.fromBlocks_one]) _ hZ
  have hM : complexify (Matrix.fromBlocks A 0 0 (1 : Matrix J J ℝ)) + complexify (Matrix.fromBlocks B 0 0 (0 : Matrix J J ℝ)) * Matrix.fromBlocks T R.transpose R W
      = Matrix.fromBlocks K (complexify B * R.transpose) 0 1 := by
    rw [hfb, hfb, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, cfy_one, cfy_zero]
    simp [hK]
  have hdet : IsUnit K.det := by
    have := hZ1.1
    rwa [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one] at this
  refine ⟨hdet, hZ1.2, ?_⟩
  -- the formula
  set N0 := complexify C + complexify D * T with hN0
  have hsm : mobius A B C D T = N0 * K⁻¹ := rfl
  have hTv : ValidGraph T := by
    refine ⟨?_, ?_⟩
    · have := hZ.1
      ext i j
      have := congrFun (congrFun this (Sum.inl i)) (Sum.inl j)
      simpa using this
    · have : (imagPart T) = (imagPart (Matrix.fromBlocks T R.transpose R W)).submatrix Sum.inl Sum.inl := by
        ext i j; rfl
      rw [this]; exact hZ.2.submatrix Sum.inl_injective
  have hsym : (N0 * K⁻¹)ᵀ = N0 * K⁻¹ := (siegel_key A B C D h1 h2 h3 T hTv).2.1
  have hKT : Kᵀ = complexify Aᵀ + T * complexify Bᵀ := by
    rw [hK, transpose_add, transpose_mul, cfy_T, cfy_T, show Tᵀ = T from hTv.1]
  have hNT : N0ᵀ = complexify Cᵀ + T * complexify Dᵀ := by
    rw [hN0, transpose_add, transpose_mul, cfy_T, cfy_T, show Tᵀ = T from hTv.1]
  have c1 : complexify Cᵀ * complexify B = complexify Aᵀ * complexify D - 1 := by
    rw [← cfy_mul, ← cfy_mul, ← cfy_one, ← cfy_sub, ← h3]; congr 1; abel
  have c2 : complexify Dᵀ * complexify B = complexify Bᵀ * complexify D := by
    rw [← cfy_mul, ← cfy_mul, h2]
  have hKTu : IsUnit Kᵀ.det := by rwa [det_transpose]
  have e12 : N0 * K⁻¹ * complexify B + (K⁻¹)ᵀ = complexify D := by
    have a : N0ᵀ * complexify B + 1 = Kᵀ * complexify D := by
      rw [hNT, hKT, Matrix.add_mul, Matrix.add_mul, Matrix.mul_assoc, Matrix.mul_assoc, c1, c2]; abel
    rw [← hsym, transpose_mul]
    have : (K⁻¹)ᵀ * N0ᵀ * complexify B + (K⁻¹)ᵀ = (K⁻¹)ᵀ * (N0ᵀ * complexify B + 1) := by
      rw [Matrix.mul_add, Matrix.mul_one, Matrix.mul_assoc]
    rw [this, a, ← Matrix.mul_assoc, transpose_nonsing_inv, nonsing_inv_mul _ hKTu, Matrix.one_mul]
  show mobius _ _ _ _ _ = _
  refine mobius_eq_of _ _ _ _ _ _ hZ1.1 ?_
  rw [hM, hfb, hfb]
  simp only [cfy_zero, cfy_one]
  rw [Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_add, hsm]
  congr 1
  · rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
    simp [hN0]
  · rw [Matrix.mul_one, ← Matrix.mul_assoc, ← Matrix.add_mul, e12]; simp
  · rw [Matrix.mul_zero, add_zero, Matrix.mul_assoc, nonsing_inv_mul _ hdet, Matrix.mul_one]
    simp
  · rw [Matrix.mul_one, ← Matrix.mul_assoc]; simp

private lemma sympl_transpose {I : Type*} [Fintype I] [DecidableEq I] (A B C D : Matrix I I ℝ)
    (hS : graphBlockSymplectic A B C D) : Aᵀ*C = Cᵀ*A ∧ Bᵀ*D = Dᵀ*B ∧ Aᵀ*D - Cᵀ*B = 1 := by
  unfold graphBlockSymplectic at hS
  simp only at hS
  set S := Matrix.fromBlocks A B C D with hSd
  set J : Matrix (I ⊕ I) (I ⊕ I) ℝ := Matrix.fromBlocks 0 1 (-1) 0 with hJ
  have hJJ : J * J = -1 := by
    rw [hJ, Matrix.fromBlocks_multiply, ← Matrix.fromBlocks_one, Matrix.fromBlocks_neg]
    congr 1 <;> simp
  have h1 : S * (J * Sᵀ * (-J)) = 1 := by
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hS, Matrix.mul_neg, hJJ, neg_neg]
  have h2 := mul_eq_one_comm.1 h1
  have h3 : Sᵀ * J * S = J := by
    have := congrArg (fun X => J * X) h2
    simp only [Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul] at this
    simp only [← Matrix.mul_assoc] at this
    rw [hJJ] at this
    simp only [Matrix.neg_mul, Matrix.one_mul, neg_neg] at this
    exact this
  rw [hSd, hJ, Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply, Matrix.fromBlocks_inj] at h3
  obtain ⟨a, b, c, d⟩ := h3
  simp only [Matrix.mul_zero, zero_add, add_zero, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul] at a b c d
  refine ⟨?_, ?_, ?_⟩
  · rw [neg_add_eq_sub, sub_eq_zero] at a; exact a
  · rw [neg_add_eq_sub, sub_eq_zero] at d; exact d
  · rw [neg_add_eq_sub] at b; exact b

/-- PDF pp.10,12–13, (3.10)–(3.12): beamsplitter with amplitude
reflectivity sin theta and the specified orientation, including the active entries. -/
theorem _root_.solution {J : Type*} [Fintype J] [DecidableEq J]
    (T : Matrix (Fin 2) (Fin 2) ℂ) (R : Matrix J (Fin 2) ℂ) (W : Matrix J J ℂ)
    (hZ : ValidGraph (Matrix.fromBlocks T R.transpose R W)) (theta : ℝ) :
    let O := beamRotation theta
    let H := complexify O * T * (complexify O).transpose
    ValidGraph (graphLocalMobius O 0 0 O (Matrix.fromBlocks T R.transpose R W)) ∧
    graphLocalMobius O 0 0 O (Matrix.fromBlocks T R.transpose R W) =
      Matrix.fromBlocks H (complexify O * R.transpose) (R * (complexify O).transpose) W ∧
    H 0 0 = T 0 0 * (Real.cos theta : ℂ)^2 + T 1 1 * (Real.sin theta : ℂ)^2 -
      T 0 1 * (Real.sin (2 * theta) : ℂ) ∧
    H 0 1 = T 0 1 * (Real.cos (2 * theta) : ℂ) +
      (1 / 2 : ℂ) * (T 0 0 - T 1 1) * (Real.sin (2 * theta) : ℂ) ∧
    H 1 1 = T 1 1 * (Real.cos theta : ℂ)^2 + T 0 0 * (Real.sin theta : ℂ)^2 +
      T 0 1 * (Real.sin (2 * theta) : ℂ)  := by
  intro O H
  have hO : Oᵀ * O = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [O, beamRotation, Matrix.mul_apply, Fin.sum_univ_two] <;>
      (try ring) <;> linear_combination Real.cos_sq_add_sin_sq theta
  have hO' : O * Oᵀ = 1 := mul_eq_one_comm.1 hO
  obtain ⟨hdet, hv, hf⟩ := loc_core O 0 0 O (by simp) (by simp) (by simp [hO]) T R W hZ
  have hK : complexify O + complexify (0 : Matrix (Fin 2) (Fin 2) ℝ) * T = complexify O := by
    rw [cfy_zero]; simp
  have hKi : (complexify O)⁻¹ = (complexify O)ᵀ := by
    apply inv_eq_right_inv
    rw [cfy_T, ← cfy_mul, hO', cfy_one]
  have hf' : graphLocalMobius O 0 0 O (Matrix.fromBlocks T R.transpose R W) =
      Matrix.fromBlocks H (complexify O * R.transpose) (R * (complexify O).transpose) W := by
    rw [hf]
    unfold mobius
    rw [hK, hKi, cfy_zero, zero_add, Matrix.mul_zero, Matrix.zero_mul, sub_zero, transpose_transpose]
  refine ⟨hv, hf', ?_, ?_, ?_⟩ <;>
    simp [H, O, beamRotation, complexify, Matrix.mul_apply, Fin.sum_univ_two, Matrix.transpose_apply] <;>
    (have hs : T 1 0 = T 0 1 := (by
      have := congrFun (congrFun hZ.1 (Sum.inl 0)) (Sum.inl 1)
      simpa using this)) <;>
    rw [hs] <;> (try rw [Complex.sin_two_mul]) <;> (try rw [Complex.cos_two_mul']) <;> ring


end QAlgorithms.Papers.Independent.Intake100.P30

end

