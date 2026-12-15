-- Prove2me | solution 1 for KingDiagonal.eq_15
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:27:38.275345+00:00
-- url     : https://prove2.me/submissions/dbffebf0-a2dd-4dbd-bab7-800019fcf734

import Mathlib
import Definitions.hex_6b.hex_92.Def_QAlgorithms_Papers_Independent_Claimed50_P48
import Definitions.hex_e0.hex_26.Def_KingDiagonal_IsDiagonalMap
import Definitions.hex_4d.hex_8b.Def_KingDiagonal_weightMatrix
import Definitions.hex_6f.hex_6b.Def_KingDiagonal_tau

open QAlgorithms QAlgorithms.Papers.Independent.Claimed50.P48
open KingDiagonal
open scoped Matrix Kronecker ComplexOrder

lemma psd_apply_eq_zero_of_diag {ι : Type*} [Fintype ι] [DecidableEq ι] {A : Matrix ι ι ℂ}
    (hA : A.PosSemidef) {i : ι} (h : A i i = 0) (j : ι) : A j i = 0 ∧ A i j = 0 := by
  have h1 : star (Pi.single i (1:ℂ)) ⬝ᵥ A *ᵥ (Pi.single i 1) = 0 := by
    simp [Matrix.mulVec_single, h]
  have h2 := (hA.dotProduct_mulVec_zero_iff _).1 h1
  have h3 : A j i = 0 := by
    have := congrFun h2 j
    simpa [Matrix.mulVec_single] using this
  refine ⟨h3, ?_⟩
  have := hA.1.apply j i
  rw [h3] at this; simpa using this

lemma superopTensor_apply {n k n' m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    (Φ : Superop n n') (Ψ : Superop k m) (X : Matrix (n × k) (n × k) ℂ) i a j b :
    superopTensor Φ Ψ X (i,a) (j,b) = ∑ c, ∑ e, ∑ d, ∑ f, X (c,e) (d,f) * (Φ (Matrix.single c d 1) i j * Ψ (Matrix.single e f 1) a b) := by
  simp [superopTensor, Matrix.sum_apply, Matrix.kroneckerMap_apply]

lemma alpha_nonneg {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {ρ : Matrix (n × k) (n × k) ℂ} (hρ : ρ.PosSemidef) (i : n) : 0 ≤ alpha ρ i := by
  unfold alpha
  rw [Complex.re_sum]
  exact Finset.sum_nonneg fun a _ => (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := (i,a)))).1

lemma alpha_zero {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {ρ : Matrix (n × k) (n × k) ℂ} (hρ : ρ.PosSemidef) {i : n} (h : alpha ρ i = 0) (a : k) (q) :
    ρ (i,a) q = 0 ∧ ρ q (i,a) = 0 := by
  have hd : ρ (i,a) (i,a) = 0 := by
    unfold alpha at h
    rw [Complex.re_sum] at h
    have hnn : ∀ b ∈ Finset.univ, 0 ≤ (ρ (i,b) (i,b)).re := fun b _ =>
      (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := (i,b)))).1
    have hre := (Finset.sum_eq_zero_iff_of_nonneg hnn).1 h a (Finset.mem_univ _)
    have him := (Complex.nonneg_iff.1 (hρ.diag_nonneg (i := (i,a)))).2
    apply Complex.ext <;> simp [hre, ← him]
  have := psd_apply_eq_zero_of_diag hρ hd q
  exact ⟨this.2, this.1⟩

lemma weight_mul_tau {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    {ρ : Matrix (n × k) (n × k) ℂ} (hρ : ρ.PosSemidef) (i j : n) (e f : k) :
    weightMatrix ρ i j * tau ρ (i,e) (j,f) = ρ (i,e) (j,f) := by
  simp only [weightMatrix, tau, Matrix.of_apply]
  by_cases hs : Real.sqrt (alpha ρ i * alpha ρ j) = 0
  · rw [Real.sqrt_eq_zero (mul_nonneg (alpha_nonneg hρ i) (alpha_nonneg hρ j))] at hs
    rcases mul_eq_zero.1 hs with h | h
    · simp [(alpha_zero hρ h e (j,f)).1]
    · simp [(alpha_zero hρ h f (i,e)).2]
  · rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs]; simp

lemma sum4_ite {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] (i j : n)
    (F : n → k → n → k → ℂ) :
    ∑ c, ∑ e, ∑ d, ∑ f, (if c = i ∧ d = j then F c e d f else 0) = ∑ e, ∑ f, F i e j f := by
  rw [Finset.sum_eq_single i]
  · refine Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single j]
    · simp
    · intro d _ hd; simp [hd]
    · simp
  · intro c _ hc; simp [hc]
  · simp

theorem solution {n k m : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]
    [Fintype m] [DecidableEq m] (Φ : Superop n n) (hΦ : IsDiagonalMap Φ)
    (Ψ : Superop k m) (hΨ : FiniteKrausCP Ψ)
    (ρ : Matrix (n × k) (n × k) ℂ) (hρ : IsDensityMatrix ρ) :
    superopTensor Φ Ψ ρ =
      (Φ (weightMatrix ρ) ⊗ₖ (Matrix.of fun _ _ => (1 : ℂ) : Matrix m m ℂ)) ⊙
        superopTensor (id : Superop n n) Ψ (tau ρ) := by
  obtain ⟨C, -, hC⟩ := hΦ
  ext ⟨i, a⟩ ⟨j, b⟩
  rw [Matrix.hadamard_apply, superopTensor_apply, superopTensor_apply, Matrix.kroneckerMap_apply]
  simp only [hC, Matrix.hadamard_apply, id, Matrix.single_apply, Matrix.of_apply, mul_one]
  have e1 : ∀ x x_1 x_2 x_3, ρ (x, x_1) (x_2, x_3) * ((C i j * if x = i ∧ x_2 = j then 1 else 0) * Ψ (Matrix.single x_1 x_3 1) a b)
      = if x = i ∧ x_2 = j then C i j * (ρ (x, x_1) (x_2, x_3) * Ψ (Matrix.single x_1 x_3 1) a b) else 0 := by
    intros; split_ifs <;> ring
  have e2 : ∀ x x_1 x_2 x_3, tau ρ (x, x_1) (x_2, x_3) * ((if x = i ∧ x_2 = j then 1 else 0) * Ψ (Matrix.single x_1 x_3 1) a b)
      = if x = i ∧ x_2 = j then tau ρ (x, x_1) (x_2, x_3) * Ψ (Matrix.single x_1 x_3 1) a b else 0 := by
    intros; split_ifs <;> ring
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
    Finset.sum_congr rfl fun x3 _ => e1 x x1 x2 x3]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x1 _ => Finset.sum_congr rfl fun x2 _ =>
    Finset.sum_congr rfl fun x3 _ => e2 x x1 x2 x3]
  rw [sum4_ite, sum4_ite (F := fun c e d f => tau ρ (c, e) (d, f) * Ψ (Matrix.single e f 1) a b)]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => ?_
  rw [← weight_mul_tau hρ.1 i j e f]; ring
