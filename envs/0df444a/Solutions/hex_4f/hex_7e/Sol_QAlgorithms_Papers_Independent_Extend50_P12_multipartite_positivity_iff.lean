-- Prove2me | solution 1 for QAlgorithms.Papers.Independent.Extend50.P12.multipartite_positivity_iff
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T02:41:02.891678+00:00
-- url     : https://prove2.me/submissions/a6020fea-a8a7-4e84-a039-dc61622aa9ef

import Definitions.hex_09.hex_7e.Def_QAlgorithms_Papers_Independent_Extend50_P12
open scoped BigOperators Matrix ComplexOrder
noncomputable section
open Matrix QAlgorithms.Papers.Independent.Extend50.P12

lemma psd_of_form {n : Type*} [Fintype n] [DecidableEq n] (M : Matrix n n ℂ)
    (h : ∀ x, 0 ≤ star x ⬝ᵥ (M *ᵥ x)) : M.PosSemidef := by
  rw [← Matrix.isPositive_toEuclideanLin_iff, LinearMap.isPositive_iff_complex]
  intro x
  have hx := h (WithLp.ofLp x)
  have e : inner ℂ (M.toEuclideanLin x) x = star (star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x)) := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [Matrix.toEuclideanLin]
    simp [dotProduct_comm]
    rw [show (starRingEnd ℂ) (M *ᵥ x.ofLp ⬝ᵥ star x.ofLp) = star (M *ᵥ x.ofLp ⬝ᵥ star x.ofLp) from rfl,
      ← star_dotProduct_star, star_star]
  rw [e]
  obtain ⟨h1, h2⟩ := Complex.nonneg_iff.mp hx
  set z := star (WithLp.ofLp x) ⬝ᵥ (M *ᵥ WithLp.ofLp x)
  refine ⟨?_, ?_⟩
  · apply Complex.ext <;> simp [← h2]
  · simpa using h1

lemma trace_mul_psd {n : Type*} [Fintype n] [DecidableEq n] (L C : Matrix n n ℂ)
    (hL : L.PosSemidef) (hC : C.PosSemidef) : 0 ≤ (L * C).trace := by
  open scoped MatrixOrder in
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hC.nonneg
  rw [star_eq_conjTranspose, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
  rw [← Matrix.mul_assoc]
  exact (hL.mul_mul_conjTranspose_same B).trace_nonneg

lemma cnn_iff (z : ℂ) : ComplexNonnegative z ↔ 0 ≤ z := by
  rw [Complex.nonneg_iff, ComplexNonnegative]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨by simp [h2], by linarith⟩

def wordEquiv (d r m : ℕ) : (Fin r → Fin d) × (Fin m → Fin d) ≃ (Fin (r + m) → Fin d) where
  toFun p := joinWords p.1 p.2
  invFun u := (fun i => u (Fin.castAdd m i), fun j => u (Fin.natAdd r j))
  left_inv p := by ext <;> simp [joinWords]
  right_inv u := by
    funext i
    refine Fin.addCases (fun i => ?_) (fun j => ?_) i <;> simp [joinWords]

lemma trace_identity {d r m : ℕ} (P : Matrix (Fin (r + m) → Fin d) (Fin (r + m) → Fin d) ℂ)
    (X : Fin r → LocalMatrix d) (C : Matrix (Fin m → Fin d) (Fin m → Fin d) ℂ) :
    Matrix.trace (P * inputOutputTensor X C) = Matrix.trace (productInputContraction P X * C) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, productInputContraction]
  rw [← (wordEquiv d r m).sum_comp, Fintype.sum_prod_type]
  have hin : ∀ u : Fin (r + m) → Fin d, ∑ v, P u v * inputOutputTensor X C v u =
      ∑ b : Fin r → Fin d, ∑ z : Fin m → Fin d, P u (joinWords b z) *
        inputOutputTensor X C (joinWords b z) u := by
    intro u
    rw [← (wordEquiv d r m).sum_comp, Fintype.sum_prod_type]
    rfl
  simp only [hin, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun z _ => ?_
  refine Finset.sum_congr rfl fun b _ => ?_
  simp [wordEquiv, inputOutputTensor, joinWords]
  ring

theorem multipartite_aux
    (d r m : ℕ) (P : Matrix (Fin (r + m) → Fin d) (Fin (r + m) → Fin d) ℂ) :
    PositiveMap (productInputContraction P) ↔ InputOutputBlockPositive P := by
  constructor
  · intro h X hX C hC
    rw [trace_identity, cnn_iff]
    exact trace_mul_psd _ _ (h X hX) hC
  · intro h X hX
    apply psd_of_form
    intro v
    have := h X hX _ (posSemidef_vecMulVec_self_star v)
    rw [trace_identity, cnn_iff] at this
    convert this using 1
    simp [Matrix.trace, Matrix.mul_apply, vecMulVec_apply, dotProduct, mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring

theorem solution
    (d r m : ℕ) (hd : 0 < d) (hr : 0 < r) (hm : 0 < m)
    (P : Matrix (Fin (r + m) → Fin d) (Fin (r + m) → Fin d) ℂ) :
    PositiveMap (productInputContraction P) ↔ InputOutputBlockPositive P :=
  multipartite_aux d r m P

end
