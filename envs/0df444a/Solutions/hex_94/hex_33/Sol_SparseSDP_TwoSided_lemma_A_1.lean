-- Prove2me | solution 1 for SparseSDP.TwoSided.lemma_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-02T13:38:31.615329+00:00
-- url     : https://prove2.me/submissions/7e8ca707-0fb2-4aff-b181-aa11f6d60662

import Definitions.hex_86.hex_94.Def_SparseSDP_TwoSided_realify
open Matrix
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
namespace SparseSDP.TwoSided

@[simp] lemma finSum_symm_addNat {n : ℕ} (i : Fin n) :
    (finSumFinEquiv.symm (i.addNat n) : Fin n ⊕ Fin n) = Sum.inr i := by
  have hi : i.addNat n = Fin.natAdd n i := by
    ext
    simp [Nat.add_comm]
  rw [hi, finSumFinEquiv_symm_apply_natAdd]


lemma derealify_half_realify {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    derealify ((1 / 2 : ℝ) • realify X) = X := by
  ext i j
  apply Complex.ext <;>
    simp [derealify, realify, Matrix.reindex, Matrix.submatrix, Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂, Matrix.map_apply,
      Matrix.smul_apply, smul_eq_mul] <;> ring

lemma realify_star {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    realify Xᴴ = (realify X)ᴴ := by
  apply ((Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm).injective)
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [realify, Matrix.reindex, Matrix.submatrix, Matrix.conjTranspose_apply,
      Matrix.map_apply, Complex.star_def]

lemma realify_mul {n : ℕ} (X Y : Matrix (Fin n) (Fin n) ℂ) :
    realify (X * Y) = realify X * realify Y := by
  unfold realify
  simp only [Matrix.reindex_apply]
  rw [Matrix.submatrix_mul_equiv]
  congr 1
  rw [Matrix.fromBlocks_multiply]
  apply Matrix.fromBlocks_inj.mpr
  constructor
  · ext i j
    simp [Matrix.mul_apply, map_sum, Complex.mul_re, Finset.sum_sub_distrib]
    ring
  constructor
  · ext i j
    simp [Matrix.mul_apply, map_sum, Complex.mul_im, Finset.sum_add_distrib, Finset.sum_neg_distrib]
    ring
  constructor
  · ext i j
    simp [Matrix.mul_apply, map_sum, Complex.mul_im, Finset.sum_add_distrib]
    ring
  · ext i j
    simp [Matrix.mul_apply, map_sum, Complex.mul_re, Finset.sum_sub_distrib]
    ring

lemma realify_posSemidef {n : ℕ} {X : Matrix (Fin n) (Fin n) ℂ} (hX : X.PosSemidef) :
    (realify X).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
  rw [hB]
  change (realify (Bᴴ * B)).PosSemidef
  rw [realify_mul, realify_star]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma ofReal_posSemidef {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Y : Matrix ι ι ℝ} (hY : Y.PosSemidef) :
    (Y.map (fun x : ℝ => (x : ℂ))).PosSemidef := by
  obtain ⟨B, hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hY.nonneg
  rw [hB]
  change ((Bᴴ * B).map (fun x : ℝ => (x : ℂ))).PosSemidef
  have he : (Bᴴ * B).map (fun x : ℝ => (x : ℂ)) =
      (B.map (fun x : ℝ => (x : ℂ)))ᴴ * B.map (fun x : ℝ => (x : ℂ)) := by
    ext i j
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, Complex.ofReal_mul]
  rw [he]
  exact Matrix.posSemidef_conjTranspose_mul_self _

lemma derealify_posSemidef {n : ℕ} {Y : Matrix (Fin (n+n)) (Fin (n+n)) ℝ}
    (hY : Y.PosSemidef) : (derealify Y).PosSemidef := by
  let E : Matrix (Fin n) (Fin n ⊕ Fin n) ℂ :=
    Matrix.fromCols (1 : Matrix (Fin n) (Fin n) ℂ) (Complex.I • (1 : Matrix (Fin n) (Fin n) ℂ))
  let B := Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm Y
  have hB : B.PosSemidef := hY.submatrix _
  have he : derealify Y = E * (B.map (fun x : ℝ => (x : ℂ))) * Eᴴ := by
    ext i j
    simp [E, B, derealify, Matrix.mul_apply, Fintype.sum_sum_type,
      Matrix.fromCols, Matrix.conjTranspose_apply, Complex.star_def, Matrix.one_apply,
      apply_ite,
      Finset.mul_sum, Finset.sum_mul,
      Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    ring_nf
    simp
  rw [he]
  exact (ofReal_posSemidef hB).mul_mul_conjTranspose_same E

lemma derealify_trace {n : ℕ} (Y : Matrix (Fin (n+n)) (Fin (n+n)) ℝ) :
    (derealify Y).trace.re = Y.trace := by
  rw [Matrix.trace]
  simp [derealify, Matrix.diag, Matrix.toBlocks₁₁, Matrix.toBlocks₂₂,
    Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.reindex, Matrix.submatrix,
    Finset.sum_add_distrib]
  change _ = ∑ i, Y i i
  rw [← finSumFinEquiv.sum_comp (fun i => Y i i), Fintype.sum_sum_type]
  simp

lemma realify_trace {n : ℕ} (X : Matrix (Fin n) (Fin n) ℂ) :
    (realify X).trace = 2 * X.trace.re := by
  simp only [Matrix.trace, Matrix.diag]
  rw [← finSumFinEquiv.sum_comp (fun i => (realify X) i i), Fintype.sum_sum_type]
  simp [realify, Matrix.reindex, Matrix.submatrix, Matrix.diag, Complex.re_sum]
  ring

lemma hs_eq_sum {𝕜 : Type*} [RCLike 𝕜] {ι : Type*} [Fintype ι]
    (A B : Matrix ι ι 𝕜) :
    hs A B = ∑ i, ∑ j, RCLike.re (star (A i j) * B i j) := by
  simp only [hs, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    map_sum]
  rw [Finset.sum_comm]

lemma realify_hs {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ)
    (Y : Matrix (Fin (n+n)) (Fin (n+n)) ℝ) :
    hs A (derealify Y) = hs (realify A) Y := by
  rw [hs_eq_sum, hs_eq_sum]
  rw [← finSumFinEquiv.sum_comp (fun i => ∑ j, RCLike.re (star ((realify A) i j) * Y i j))]
  simp_rw [← finSumFinEquiv.sum_comp (fun j => RCLike.re (star ((realify A) _ j) * Y _ j))]
  simp [Fintype.sum_sum_type, derealify, realify, Matrix.reindex, Matrix.submatrix,
    Matrix.toBlocks₁₁, Matrix.toBlocks₁₂, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂,
    Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    mul_add, mul_sub]
  ring

noncomputable def cvec {n : ℕ} (v : Fin (n+n) → ℝ) : Fin n → ℂ :=
  fun i => (v (finSumFinEquiv (Sum.inl i)) : ℂ) +
    Complex.I * (v (finSumFinEquiv (Sum.inr i)) : ℂ)

noncomputable def rvec {n : ℕ} (v : Fin n → ℂ) : Fin (n+n) → ℝ :=
  fun i => Sum.elim (fun k => (v k).re) (fun k => (v k).im) (finSumFinEquiv.symm i)

lemma cvec_rvec {n : ℕ} (v : Fin n → ℂ) : cvec (rvec v) = v := by
  ext i
  apply Complex.ext <;> simp [cvec, rvec]

lemma rvec_cvec {n : ℕ} (v : Fin (n+n) → ℝ) : rvec (cvec v) = v := by
  apply (Equiv.arrowCongr finSumFinEquiv (Equiv.refl ℝ)).symm.injective
  ext i
  rcases i with i | i <;> simp [rvec, cvec, Equiv.arrowCongr]

lemma cvec_injective {n : ℕ} : Function.Injective (@cvec n) := by
  intro x y h
  have := congrArg rvec h
  simpa only [rvec_cvec] using this

lemma cvec_smul {n : ℕ} (a : ℝ) (v : Fin (n+n) → ℝ) :
    cvec (a • v) = (a : ℂ) • cvec v := by
  ext i
  simp [cvec, Complex.ofReal_mul]
  ring

lemma cvec_zero {n : ℕ} : cvec (0 : Fin (n+n) → ℝ) = 0 := by
  ext i
  simp [cvec]

lemma cvec_mulVec {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) (v : Fin (n+n) → ℝ) :
    cvec (realify A *ᵥ v) = A *ᵥ cvec v := by
  ext i
  simp only [cvec, Matrix.mulVec, dotProduct]
  simp_rw [← finSumFinEquiv.sum_comp (fun j => (realify A) _ j * v j)]
  apply Complex.ext <;>
    simp [Fintype.sum_sum_type, realify, Matrix.reindex, Matrix.submatrix,
      Complex.mul_re, Complex.mul_im, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      Finset.sum_neg_distrib, mul_add, mul_sub]

lemma realify_lamMax {n : ℕ} (A : Matrix (Fin n) (Fin n) ℂ) :
    lamMax (realify A) = lamMax A := by
  unfold lamMax
  change sSup {μ : ℝ | ∃ v : Fin (n+n) → ℝ, v ≠ 0 ∧ realify A *ᵥ v = μ • v} =
    sSup {μ : ℝ | ∃ v : Fin n → ℂ, v ≠ 0 ∧ A *ᵥ v = (μ : ℂ) • v}
  congr 1
  ext μ
  constructor
  · rintro ⟨v, hv, he⟩
    refine ⟨cvec v, ?_, ?_⟩
    · intro hz
      apply hv
      apply cvec_injective
      simpa only [cvec_zero] using hz
    · have := congrArg cvec he
      simpa only [cvec_mulVec, cvec_smul] using this
  · rintro ⟨v, hv, he⟩
    refine ⟨rvec v, ?_, ?_⟩
    · intro hz
      apply hv
      have := congrArg cvec hz
      simpa only [cvec_rvec, cvec_zero] using this
    · apply cvec_injective
      rw [cvec_mulVec, cvec_smul, cvec_rvec, he]

lemma realify_adj {n m : ℕ} (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (y : Fin m → ℝ) :
    realify (adj A y) = adj (fun j => realify (A j)) y := by
  apply (Matrix.reindex finSumFinEquiv.symm finSumFinEquiv.symm).injective
  ext i j
  rcases i with i | i <;> rcases j with j | j <;>
    simp [realify, adj, Matrix.reindex, Matrix.submatrix, Matrix.sum_apply,
      Complex.mul_re, Complex.mul_im, Finset.sum_neg_distrib]

lemma derealify_spect {n : ℕ} {R : ℝ} {Y : Matrix (Fin (n+n)) (Fin (n+n)) ℝ}
    (hY : Y ∈ (Spect R : Set (Matrix (Fin (n+n)) (Fin (n+n)) ℝ))) :
    derealify Y ∈ (Spect R : Set (Matrix (Fin n) (Fin n) ℂ)) := by
  exact ⟨derealify_posSemidef hY.1, (derealify_trace Y).trans hY.2⟩

lemma half_realify_spect {n : ℕ} {R : ℝ} {X : Matrix (Fin n) (Fin n) ℂ}
    (hX : X ∈ (Spect R : Set (Matrix (Fin n) (Fin n) ℂ))) :
    ((1/2 : ℝ) • realify X) ∈ (Spect R : Set (Matrix (Fin (n+n)) (Fin (n+n)) ℝ)) := by
  constructor
  · exact (realify_posSemidef hX.1).smul (by norm_num : (0 : ℝ) ≤ 1/2)
  · change (((1/2 : ℝ) • realify X).trace) = R
    rw [Matrix.trace_smul, realify_trace]
    change 1/2 * (2 * X.trace.re) = R
    rw [show 1/2 * (2 * X.trace.re) = X.trace.re by ring]
    exact hX.2

end SparseSDP.TwoSided

open SparseSDP.TwoSided in
theorem solution {n m : ℕ} [NeZero m] (A : Fin m → Matrix (Fin n) (Fin n) ℂ) (R r : ℝ)
    (hA : ∀ j, (A j).IsHermitian) (hR : 0 < R) (hr : 0 < r) :
    (∀ Y ∈ (Spect R : Set (Matrix (Fin (n + n)) (Fin (n + n)) ℝ)),
      derealify Y ∈ (Spect R : Set (Matrix (Fin n) (Fin n) ℂ)) ∧
      ∀ j, hs (A j) (derealify Y) = hs (realify (A j)) Y) ∧
    (∀ X ∈ (Spect R : Set (Matrix (Fin n) (Fin n) ℂ)),
      ((1 / 2 : ℝ) • realify X) ∈ (Spect R : Set (Matrix (Fin (n + n)) (Fin (n + n)) ℝ)) ∧
      derealify ((1 / 2 : ℝ) • realify X) = X) ∧
    (∀ y : Fin m → ℝ, lamMax (adj (fun j => realify (A j)) y) = lamMax (adj A y)) ∧
    saddleValue (fun j => realify (A j)) R r = saddleValue A R r ∧
    (∀ Y ∈ (Spect R : Set (Matrix (Fin (n + n)) (Fin (n + n)) ℝ)), ∀ y ∈ Simplex m r,
      gap (fun j => realify (A j)) R r Y y = gap A R r (derealify Y) y)  := by
  classical
  have hspec : ∀ y : Fin m → ℝ,
      lamMax (adj (fun j => realify (A j)) y) = lamMax (adj A y) := by
    intro y
    rw [← realify_adj, realify_lamMax]
  have hpay : ∀ Y : Matrix (Fin (n+n)) (Fin (n+n)) ℝ,
      minOver (fun j => hs (realify (A j)) Y) = minOver (fun j => hs (A j) (derealify Y)) := by
    intro Y
    congr 1
    funext j
    exact (realify_hs (A j) Y).symm
  refine ⟨?_, ?_, hspec, ?_, ?_⟩
  · intro Y hY
    exact ⟨derealify_spect hY, fun j => realify_hs (A j) Y⟩
  · intro X hX
    exact ⟨half_realify_spect hX, derealify_half_realify X⟩
  · unfold saddleValue
    congr 1
    ext v
    constructor
    · rintro ⟨Y, hY, hv⟩
      exact ⟨derealify Y, derealify_spect hY, by simpa only [hpay] using hv⟩
    · rintro ⟨X, hX, hv⟩
      refine ⟨(1/2 : ℝ) • realify X, half_realify_spect hX, ?_⟩
      simpa only [hpay, derealify_half_realify] using hv
  · intro Y hY y hy
    unfold gap
    rw [hspec, hpay]

