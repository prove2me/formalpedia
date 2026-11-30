-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Intake100.P30.fourier_and_double_fourier
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-28T18:04:45.757255+00:00
-- url     : https://prove2.me/submissions/4392c386-03ff-47c1-9d02-d7a0ab9ff740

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

private lemma one_eq {J : Type*} [Fintype J] [DecidableEq J] (a b c d : ℝ) (Z : Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ) :
    oneAction a b c d Z = mobius (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => a) 0 0 (1 : Matrix J J ℝ))
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => b) 0 0 (0 : Matrix J J ℝ))
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => c) 0 0 (0 : Matrix J J ℝ))
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => d) 0 0 (1 : Matrix J J ℝ)) Z := rfl

private lemma og_eq {J : Type*} (t : ℂ) (r : J → ℂ) (W : Matrix J J ℂ) : oneGraph t r W =
    Matrix.fromBlocks (Matrix.of fun _ _ : Unit => t) (Matrix.of fun _ j => r j) (Matrix.of fun j (_ : Unit) => r j) W := rfl

private lemma one_sympl {J : Type*} [Fintype J] [DecidableEq J] (a b c d : ℝ) (hS : a * d - b * c = 1) (Z : Matrix (Unit ⊕ J) (Unit ⊕ J) ℂ) (hZ : ValidGraph Z) :
    ValidGraph (oneAction a b c d Z) := by
  have hc : ∀ x y : ℝ, (Matrix.of fun _ _ : Unit => x) * (Matrix.of fun _ _ : Unit => y) = Matrix.of fun _ _ => x * y := by
    intro x y; ext i j; simp [Matrix.mul_apply]
  have ht : ∀ x : ℝ, (Matrix.of fun _ _ : Unit => x)ᵀ = Matrix.of fun _ _ => x := fun x => rfl
  have key : ∀ x y z w : ℝ, (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => x) 0 0 (y • (1 : Matrix J J ℝ)))ᵀ *
      (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => z) 0 0 (w • (1 : Matrix J J ℝ)))
      = Matrix.fromBlocks (Matrix.of fun _ _ => x * z) 0 0 ((y*w) • (1 : Matrix J J ℝ)) := by
    intro x y z w
    rw [Matrix.fromBlocks_transpose, Matrix.fromBlocks_multiply]
    simp [ht, hc, smul_smul, mul_comm]
  have o1 : (1 : Matrix J J ℝ) = (1:ℝ) • (1 : Matrix J J ℝ) := (one_smul _ _).symm
  have o0 : (0 : Matrix J J ℝ) = (0:ℝ) • (1 : Matrix J J ℝ) := (zero_smul _ _).symm
  have kA : Matrix.fromBlocks (Matrix.of fun _ _ : Unit => a) 0 0 (1 : Matrix J J ℝ) = Matrix.fromBlocks (Matrix.of fun _ _ : Unit => a) 0 0 ((1:ℝ) • (1 : Matrix J J ℝ)) := by rw [one_smul]
  have kB : Matrix.fromBlocks (Matrix.of fun _ _ : Unit => b) 0 0 (0 : Matrix J J ℝ) = Matrix.fromBlocks (Matrix.of fun _ _ : Unit => b) 0 0 ((0:ℝ) • (1 : Matrix J J ℝ)) := by rw [zero_smul]
  have kC : Matrix.fromBlocks (Matrix.of fun _ _ : Unit => c) 0 0 (0 : Matrix J J ℝ) = Matrix.fromBlocks (Matrix.of fun _ _ : Unit => c) 0 0 ((0:ℝ) • (1 : Matrix J J ℝ)) := by rw [zero_smul]
  have kD : Matrix.fromBlocks (Matrix.of fun _ _ : Unit => d) 0 0 (1 : Matrix J J ℝ) = Matrix.fromBlocks (Matrix.of fun _ _ : Unit => d) 0 0 ((1:ℝ) • (1 : Matrix J J ℝ)) := by rw [one_smul]
  rw [one_eq]
  refine (siegel_key _ _ _ _ ?_ ?_ ?_ Z hZ).2
  · rw [kA, kC, key, key]; simp [mul_comm]
  · rw [kB, kD, key, key]; simp [mul_comm]
  · rw [kA, kB, kC, kD, key, key]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;> simp [Matrix.one_apply]
    rw [mul_comm c b]; exact hS

private lemma one_formula {J : Type*} [Fintype J] [DecidableEq J] (a b c d : ℝ) (hS : a * d - b * c = 1) (t : ℂ) (r : J → ℂ) (W : Matrix J J ℂ)
    (hden : (a:ℂ) + (b:ℂ) * t ≠ 0) :
    oneAction a b c d (oneGraph t r W) =
      oneGraph (((c : ℂ) + (d : ℂ) * t) / ((a : ℂ) + (b : ℂ) * t))
        (fun j => r j / ((a : ℂ) + (b : ℂ) * t))
        (fun j k => W j k - (b : ℂ) * r j * r k / ((a : ℂ) + (b : ℂ) * t)) := by
  have hS' : (a:ℂ) * d - b * c = 1 := by exact_mod_cast hS
  have hM : complexify (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => a) 0 0 (1 : Matrix J J ℝ))
      + complexify (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => b) 0 0 (0 : Matrix J J ℝ)) * oneGraph t r W
      = Matrix.fromBlocks (Matrix.of fun _ _ : Unit => (a:ℂ) + b * t) (Matrix.of fun _ j => (b:ℂ) * r j) 0 1 := by
    rw [og_eq]
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, complexify, Matrix.one_apply, apply_ite Complex.ofReal]
  have hu : IsUnit (complexify (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => a) 0 0 (1 : Matrix J J ℝ))
      + complexify (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => b) 0 0 (0 : Matrix J J ℝ)) * oneGraph t r W).det := by
    rw [hM, Matrix.det_fromBlocks_zero₂₁, Matrix.det_unique, Matrix.det_one, mul_one, isUnit_iff_ne_zero]
    exact hden
  rw [one_eq]
  refine mobius_eq_of _ _ _ _ _ _ hu ?_
  have hd2 : t * (b:ℂ) + (a:ℂ) ≠ 0 := by rwa [mul_comm, add_comm]
  have hd3 : (a:ℂ) + t * (b:ℂ) ≠ 0 := by rwa [mul_comm]
  have hd4 : (b:ℂ) * t + (a:ℂ) ≠ 0 := by rwa [add_comm]
  have key : Matrix.fromBlocks (Matrix.of fun _ _ : Unit => ((c : ℂ) + (d : ℂ) * t) / ((a : ℂ) + (b : ℂ) * t))
        (Matrix.of fun _ j => r j / ((a : ℂ) + (b : ℂ) * t))
        (Matrix.of fun j (_ : Unit) => r j / ((a : ℂ) + (b : ℂ) * t))
        (Matrix.of fun j k => W j k - (b : ℂ) * r j * r k / ((a : ℂ) + (b : ℂ) * t))
      * Matrix.fromBlocks (Matrix.of fun _ _ : Unit => (a:ℂ) + b * t) (Matrix.of fun _ j => (b:ℂ) * r j) 0 1
      = complexify (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => c) 0 0 (0 : Matrix J J ℝ))
        + complexify (Matrix.fromBlocks (Matrix.of fun _ _ : Unit => d) 0 0 (1 : Matrix J J ℝ)) *
          Matrix.fromBlocks (Matrix.of fun _ _ : Unit => t) (Matrix.of fun _ j => r j) (Matrix.of fun j (_ : Unit) => r j) W := by
    ext i j
    rcases i with i | i <;> rcases j with j | j <;>
      simp [Matrix.mul_apply, Fintype.sum_sum_type, complexify, Matrix.one_apply, apply_ite Complex.ofReal] <;>
      (try field_simp) <;> (try ring) <;> (try linear_combination (- r j) * hS') <;> (try linear_combination (- r i) * hS')
  rw [hM]
  exact key

private lemma den_ne {J : Type*} [Fintype J] [DecidableEq J] (a b c d : ℝ) (hS : a * d - b * c = 1) (t : ℂ) (r : J → ℂ) (W : Matrix J J ℂ)
    (hZ : ValidGraph (oneGraph t r W)) : (a:ℂ) + (b:ℂ) * t ≠ 0 := by
  have ht : 0 < t.im := by
    exact hZ.2.diag_pos (i := Sum.inl ())
  intro h
  have h1 := congrArg Complex.im h
  have h2 := congrArg Complex.re h
  simp at h1 h2
  have hb : b = 0 := h1.resolve_right ht.ne'
  rw [hb] at h2 hS
  simp at h2
  rw [h2] at hS; simp at hS

/-- PDF p.12, (3.20)–(3.21): F=Sphase(-pi/2) and F^2.
The F^2 polynomial formula also extends to every finite ideal graph, including t=0. -/
theorem _root_.solution {J : Type*} [Fintype J] [DecidableEq J]
    (t : ℂ) (r : J → ℂ) (W : Matrix J J ℂ) (hZ : ValidGraph (oneGraph t r W)) :
    t ≠ 0 ∧
    oneAction 0 (-1) 1 0 (oneGraph t r W) =
      oneGraph (-t⁻¹) (fun j => -t⁻¹ * r j) (fun j k => W j k - t⁻¹ * r j * r k) ∧
    oneAction 0 (-1) 1 0 (oneAction 0 (-1) 1 0 (oneGraph t r W)) = oneGraph t (-r) W ∧
    (∀ (t0 : ℂ) (r0 : J → ℂ) (W0 : Matrix J J ℂ),
      oneAction (-1) 0 0 (-1) (oneGraph t0 r0 W0) = oneGraph t0 (-r0) W0)  := by
  have hS : (0:ℝ) * 0 - (-1) * 1 = 1 := by norm_num
  have hd := den_ne _ _ _ _ hS t r W hZ
  have ht : t ≠ 0 := by
    intro h; apply hd; rw [h]; simp
  have f1 : oneAction 0 (-1) 1 0 (oneGraph t r W) =
      oneGraph (-t⁻¹) (fun j => -t⁻¹ * r j) (fun j k => W j k - t⁻¹ * r j * r k) := by
    rw [one_formula _ _ _ _ hS t r W hd]
    have e0 : ((0:ℝ):ℂ) + ((-1 : ℝ):ℂ) * t = -t := by simp
    rw [e0]
    congr 1
    · simp [neg_div_neg_eq, div_eq_mul_inv]
    · funext j; simp [div_eq_mul_inv, mul_comm]
    · ext j k; simp [div_eq_mul_inv]; ring
  have f4 : ∀ (t0 : ℂ) (r0 : J → ℂ) (W0 : Matrix J J ℂ),
      oneAction (-1) 0 0 (-1) (oneGraph t0 r0 W0) = oneGraph t0 (-r0) W0 := by
    intro t0 r0 W0
    rw [one_formula _ _ _ _ (by norm_num) t0 r0 W0 (by simp)]
    congr 1
    · push_cast; field_simp; ring
    · funext j; push_cast; simp [div_neg]
    · ext j k; push_cast; ring
  refine ⟨ht, f1, ?_, f4⟩
  rw [f1]
  have hd2 : ((0:ℝ):ℂ) + ((-1 : ℝ):ℂ) * (-t⁻¹) ≠ 0 := by simpa using ht
  refine (one_formula _ _ _ _ hS _ _ _ hd2).trans ?_
  congr 1
  · push_cast; field_simp; ring
  · funext j; simp only [Pi.neg_apply]; push_cast; field_simp; ring
  · ext j k; push_cast; field_simp; ring


end QAlgorithms.Papers.Independent.Intake100.P30

end

