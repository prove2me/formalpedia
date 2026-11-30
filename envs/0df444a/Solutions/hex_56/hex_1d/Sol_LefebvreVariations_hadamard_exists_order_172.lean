-- Prove2me | solution 1 for LefebvreVariations.hadamard_exists_order_172
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T11:49:10.770132+00:00
-- url     : https://prove2.me/submissions/6b005d86-485c-47e7-8a43-42759bcb6237

import Mathlib


open Matrix

namespace Hadamard172

/-- First rows of four symmetric circulant Williamson matrices of order 43; bit `c` set means `-1`. -/
def seqMask (k : ℕ) : ℕ := [4923307795939, 1431347407656, 2231983365636, 7905464307918].getD k 0

/-- Williamson array: block `(p, r)` is `sgn p r • X_{idx p r}`. -/
def idx (p r : ℕ) : ℕ := ([[0, 1, 2, 3], [1, 0, 3, 2], [2, 3, 0, 1], [3, 2, 1, 0]].getD p []).getD r 0

def sgn (p r : ℕ) : ℤ :=
  ([[1, 1, 1, 1], [-1, 1, -1, 1], [-1, 1, 1, -1], [-1, -1, 1, 1]].getD p []).getD r 0

/-- Entry `c` of the first row of block `(p, r)`. -/
def W (p r c : ℕ) : ℤ := sgn p r * if (seqMask (idx p r)).testBit c then -1 else 1

/-- Inner product of block rows `p` and `q` at relative shift `d`. -/
def F (p q d : ℕ) : ℤ :=
  ((List.range 4).map fun r =>
    ((List.range 43).map fun c => W p r c * W q r ((c + d) % 43)).sum).sum

def check : Bool :=
  (List.range 4).all fun p => (List.range 4).all fun q => (List.range 43).all fun d =>
    F p q d == if p = q ∧ d = 0 then 172 else 0

theorem check_eq : check = true := by decide +kernel

theorem sum_range_list (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

/-- The 172×172 matrix indexed by (block, position). -/
def H : Matrix (Fin 4 × Fin 43) (Fin 4 × Fin 43) ℤ := fun x y => W x.1 y.1 (y.2 - x.2 : Fin 43)

theorem F_fin (p q : Fin 4) (d : Fin 43) :
    ∑ r : Fin 4, ∑ c : Fin 43, W p r c * W q r (c + d : Fin 43) = F p q d := by
  rw [F, sum_range_list, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [sum_range_list, ← Fin.sum_univ_eq_sum_range (fun c => W p r c * W q r ((c + d) % 43))]
  simp [Fin.val_add]

theorem H_gram (x y : Fin 4 × Fin 43) :
    ∑ z, H x z * H y z = if x = y then 172 else 0 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨q, b⟩ := y
  rw [Fintype.sum_prod_type]
  simp only [H]
  have hshift : ∀ r : Fin 4, ∑ c : Fin 43, W p r (c - a : Fin 43) * W q r (c - b : Fin 43)
      = ∑ c : Fin 43, W p r c * W q r (c + (a - b) : Fin 43) := by
    intro r
    rw [← Equiv.sum_comp (Equiv.addRight a)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Equiv.coe_addRight, add_sub_cancel_right]
    congr 3
    abel
  simp only [hshift, F_fin]
  have h := check_eq
  simp only [check, List.all_eq_true, List.mem_range, beq_iff_eq] at h
  rw [h p p.isLt q q.isLt ((a - b : Fin 43) : ℕ) (a - b).isLt]
  have : (p.val = q.val ∧ (a - b).val = 0) ↔ (p, a) = (q, b) := by
    rw [Prod.mk.injEq, Fin.val_inj, ← Fin.val_zero 43, Fin.val_inj, sub_eq_zero]
  simp only [this]

theorem sgn_pm (p r : Fin 4) : sgn p r = 1 ∨ sgn p r = -1 := by
  fin_cases p <;> fin_cases r <;> simp [sgn]

theorem H_pm (x y : Fin 4 × Fin 43) : H x y = 1 ∨ H x y = -1 := by
  simp only [H, W]
  rcases sgn_pm x.1 y.1 with h | h <;> rw [h] <;> split_ifs <;> simp

end Hadamard172

open Hadamard172 in
theorem hadamard172_gram :
    ∃ M : Matrix (Fin (4 * 43)) (Fin (4 * 43)) ℝ,
      (∀ i j, M i j ∈ ({1, -1} : Finset ℝ)) ∧
      M * Mᵀ = ((4 * 43 : ℕ) : ℝ) • (1 : Matrix (Fin (4 * 43)) (Fin (4 * 43)) ℝ) := by
  let e := (finProdFinEquiv : Fin 4 × Fin 43 ≃ Fin (4 * 43))
  refine ⟨Matrix.of fun i j => (H (e.symm i) (e.symm j) : ℝ), ?_, ?_⟩
  · intro i j
    rcases H_pm (e.symm i) (e.symm j) with h | h <;> simp [h]
  · ext i j
    rw [mul_apply, Matrix.smul_apply, one_apply]
    simp only [transpose_apply, Matrix.of_apply]
    rw [← e.sum_comp]
    simp only [Equiv.symm_apply_apply]
    have h := H_gram (e.symm i) (e.symm j)
    have hc : ∑ z, (H (e.symm i) z : ℝ) * (H (e.symm j) z : ℝ)
        = ((∑ z, H (e.symm i) z * H (e.symm j) z : ℤ) : ℝ) := by push_cast; rfl
    rw [hc, h]
    simp only [e.symm.injective.eq_iff]
    split_ifs <;> simp

theorem solution :
    ∃ M : Matrix (Fin (4 * 43)) (Fin (4 * 43)) ℝ,
      (∀ i j, M i j ∈ ({1, -1} : Finset ℝ)) ∧
      |M.det| = ((4 * 43 : ℕ) : ℝ) ^ (((4 * 43 : ℕ) : ℝ) / 2) := by
  obtain ⟨M, hpm, hM⟩ := hadamard172_gram
  refine ⟨M, hpm, ?_⟩
  have hdet : M.det ^ 2 = ((172 : ℝ) ^ 86) ^ 2 := by
    have := congrArg Matrix.det hM
    rw [det_mul, det_transpose, det_smul, det_one, Fintype.card_fin] at this
    rw [sq, this]; norm_num
  have hrhs : ((4 * 43 : ℕ) : ℝ) ^ (((4 * 43 : ℕ) : ℝ) / 2) = (172 : ℝ) ^ 86 := by
    rw [show (((4 * 43 : ℕ) : ℝ) / 2) = ((86 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hrhs]
  rw [← sq_abs] at hdet
  exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).mp hdet
