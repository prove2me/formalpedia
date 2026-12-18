-- Prove2me | solution 1 for ProperIsometry.matrix_algebras_of_proper_isometry
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T07:33:39.500018+00:00
-- url     : https://prove2.me/submissions/03bc36ec-aaa7-4b60-a02c-fc4aaf9c88cb

import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.CStarAlgebra.Hom
import Mathlib.Algebra.Star.BigOperators

open Finset
open scoped Matrix.Norms.L2Operator
noncomputable section
namespace ProperIsometry

variable {A : Type*} [CStarAlgebra A] {v : A}

def defect (v : A) := 1 - v * star v

def col (v : A) (i : ℕ) := v ^ i * defect v

def unitAt (v : A) (i j : ℕ) := col v i * star (col v j)

lemma defect_star (v : A) : star (defect v) = defect v := by
  simp [defect]

lemma defect_mul (hv : star v * v = 1) : defect v * v = 0 := by
  rw [defect, sub_mul, one_mul, mul_assoc, hv, mul_one, sub_self]

lemma defect_sq (hv : star v * v = 1) : defect v * defect v = defect v := by
  conv_lhs => rhs; unfold defect
  rw [mul_sub, mul_one, ← mul_assoc, defect_mul hv, zero_mul, sub_zero]

@[simp] lemma col_zero (v : A) : col v 0 = defect v := by simp [col]

lemma col_succ (v : A) (i : ℕ) : col v (i + 1) = v * col v i := by
  rw [col, pow_succ', mul_assoc, col]

lemma col_defect (hv : star v * v = 1) (i : ℕ) :
    col v i * defect v = col v i := by
  rw [col, mul_assoc, defect_sq hv]

lemma orthogonal (hv : star v * v = 1) (i j : ℕ) :
    star (col v i) * col v j = if i = j then defect v else 0 := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => simp [defect_star, defect_sq hv]
    | succ j => simp [defect_star, col_succ, ← mul_assoc, defect_mul hv]
  | succ i ih =>
    cases j with
    | zero =>
      have h := congrArg star (defect_mul hv)
      rw [star_mul, defect_star, star_zero] at h
      simp [col_succ, mul_assoc, h]
    | succ j =>
      rw [col_succ, col_succ, star_mul, mul_assoc, ← mul_assoc (star v), hv, one_mul, ih]
      simp

@[simp] theorem star_unitAt (v : A) (i j : ℕ) :
    star (unitAt v i j) = unitAt v j i := by simp [unitAt]

theorem mul_unitAt (hv : star v * v = 1) (i j k l : ℕ) :
    unitAt v i j * unitAt v k l = if j = k then unitAt v i l else 0 := by
  unfold unitAt
  rw [← mul_assoc, mul_assoc (col v i), orthogonal hv]
  split <;> simp [col_defect hv]

lemma read_unit (hv : star v * v = 1) (i j k l : ℕ) :
    star (col v i) * unitAt v k l * col v j =
      if i = k then (if l = j then defect v else 0) else 0 := by
  rw [unitAt, ← mul_assoc, mul_assoc, orthogonal hv, orthogonal hv]
  split <;> split <;> simp [defect_sq hv]

variable {n : ℕ}

def embed (v : A) (M : Matrix (Fin n) (Fin n) ℂ) : A :=
  ∑ i, ∑ j, M i j • unitAt v i j

lemma read_entry (hv : star v * v = 1) (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    star (col v i) * embed v M * col v j = M i j • defect v := by
  simp only [embed, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    read_unit hv, Fin.val_inj]
  simp [smul_ite]

lemma unit_mul_embed (hv : star v * v = 1) (M : Matrix (Fin n) (Fin n) ℂ) (i j : Fin n) :
    unitAt v i j * embed v M = ∑ l, M j l • unitAt v i l := by
  unfold embed
  rw [Finset.sum_comm, Finset.mul_sum]
  simp [Finset.mul_sum, mul_unitAt hv, Fin.val_inj, smul_ite]

lemma embed_mul (hv : star v * v = 1) (M N : Matrix (Fin n) (Fin n) ℂ) :
    embed v (M * N) = embed v M * embed v N := by
  conv_rhs => lhs; unfold embed
  simp only [Finset.sum_mul, smul_mul_assoc, unit_mul_embed hv, Finset.smul_sum, smul_smul]
  simp only [embed, Matrix.mul_apply, Finset.sum_smul]
  exact sum_congr rfl fun _ _ => Finset.sum_comm

def embedding (hv : star v * v = 1) (n : ℕ) :
    Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A where
  toFun := embed v
  map_zero' := by simp [embed]
  map_add' := by intros; simp [embed, add_smul, sum_add_distrib]
  map_smul' := by intros; simp [embed, Finset.smul_sum, smul_smul]
  map_mul' := embed_mul hv
  map_star' := by
    intro M
    simp only [embed, Matrix.star_apply, star_sum, star_smul, star_unitAt]
    exact Finset.sum_comm

theorem embedding_injective (hv : star v * v = 1) (hp : v * star v ≠ 1) (n : ℕ) :
    Function.Injective (embedding hv n) := by
  have hd : defect v ≠ 0 := sub_ne_zero.mpr (Ne.symm hp)
  intro M N h
  change embed v M = embed v N at h
  ext i j
  apply smul_left_injective ℂ hd
  change M i j • defect v = N i j • defect v
  rw [← read_entry hv, ← read_entry hv, h]

/-- Every unital C*-algebra with a proper isometry contains isometric copies of
all finite complex matrix algebras, with the usual operator norm. -/
theorem contains_matrices (hv : star v * v = 1) (hp : v * star v ≠ 1) (n : ℕ) :
    ∃ φ : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A, Isometry φ :=
  ⟨embedding hv n, NonUnitalStarAlgHom.isometry _ (embedding_injective hv hp n)⟩

theorem unitAt_ne_zero (hv : star v * v = 1) (hp : v * star v ≠ 1) (i j : ℕ) :
    unitAt v i j ≠ 0 := by
  intro h
  have hr := read_unit hv i j i j
  simp only [h, mul_zero, zero_mul, if_true] at hr
  exact hp (sub_eq_zero.mp hr.symm).symm

lemma diagonal (hv : star v * v = 1) (i : ℕ) :
    unitAt v i i = v^i * star (v^i) - v^(i+1) * star (v^(i+1)) := by
  rw [unitAt, col, star_mul, defect_star, ← mul_assoc, mul_assoc (v^i), defect_sq hv,
    defect, mul_sub, mul_one, sub_mul, pow_succ, star_mul]
  simp only [mul_assoc]

/-- The image of the identity is the sum of the first n shifted defects. -/
theorem image_one (hv : star v * v = 1) (n : ℕ) :
    embedding hv n 1 = 1 - v^n * star (v^n) := by
  change embed v (1 : Matrix (Fin n) (Fin n) ℂ) = _
  have h : embed v (1 : Matrix (Fin n) (Fin n) ℂ) = ∑ i ∈ range n, unitAt v i i := by
    rw [← Fin.sum_univ_eq_sum_range (fun i => unitAt v i i)]
    simp [embed, Matrix.one_apply, ite_smul]
  rw [h]
  simp_rw [diagonal hv]
  rw [sum_range_sub' (fun i => v^i * star (v^i))]
  simp

/-- A single embedding with the operator norm and a specified support projection. -/
theorem matrix_corner (hv : star v * v = 1) (hp : v * star v ≠ 1) (n : ℕ) :
    ∃ φ : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A,
      Isometry φ ∧ φ 1 = 1 - v^n * star (v^n) ∧ φ 1 ≠ 1 := by
  refine ⟨embedding hv n, NonUnitalStarAlgHom.isometry _ (embedding_injective hv hp n),
    image_one hv n, ?_⟩
  rw [image_one hv, Ne, sub_eq_self]
  intro hz
  have hc : star (v^n) * v^n = 1 := by
    rw [star_pow]
    exact pow_mul_pow_eq_one n hv
  have he : (1 : A) = 0 := by
    calc
      _ = star (v^n) * (v^n * star (v^n)) * v^n := by
        rw [← mul_assoc, hc, one_mul, hc]
      _ = 0 := by rw [hz, mul_zero, zero_mul]
  exact hp (by rw [← one_mul (v * star v), he, zero_mul])

end ProperIsometry

theorem solution {A : Type*} [CStarAlgebra A] {v : A}
    (hv : star v * v = 1) (hp : v * star v ≠ 1) (n : ℕ) :
    ∃ φ : Matrix (Fin n) (Fin n) ℂ →⋆ₙₐ[ℂ] A,
      Isometry φ ∧ φ 1 = 1 - v^n * star (v^n) ∧ φ 1 ≠ 1 := by
  exact ProperIsometry.matrix_corner hv hp n
