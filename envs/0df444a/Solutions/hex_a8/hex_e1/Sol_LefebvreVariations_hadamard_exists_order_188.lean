-- Prove2me | solution 1 for LefebvreVariations.hadamard_exists_order_188
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-11-29T21:31:14.639948+00:00
-- url     : https://prove2.me/submissions/cf412334-8d4a-42f2-a3ff-802623680b48

import Mathlib

open Matrix

namespace Hadamard188

/-- First rows of the 16 blocks of a Goethals–Seidel matrix of order 188 (Đoković 2008); bit `c` set means `-1`. -/
def mask (p r : ℕ) : ℕ :=
  ([[4626135339998, 30508212399068, 45954242257071, 10295153645618],
    [110229275956259, 4626135339998, 119817107919195, 67349996401893],
    [94783246098256, 20920380436132, 4626135339998, 124290359935113],
    [130442334709709, 73387491953434, 16447128420214, 4626135339998]].getD p []).getD r 0

def W (p r c : ℕ) : ℤ := if (mask p r).testBit c then -1 else 1

/-- Diagonal blocks are circulant (entry `v (j - i)`), the others back-circulant (entry `v (i + j)`). -/
def H : Matrix (Fin 4 × Fin 47) (Fin 4 × Fin 47) ℤ := fun x y =>
  W x.1 y.1 (if x.1 = y.1 then (y.2 - x.2 : Fin 47) else (x.2 + y.2 : Fin 47))

/-- Correlation of block `(p, r)` with block `(q, r)` at shift `x`. -/
def corr (p q r x : ℕ) : ℤ :=
  ((List.range 47).map fun c =>
    W p r ((c + if p = r then 0 else x) % 47) * W q r ((c + if p = r then x else 0) % 47)).sum

/-- Same-type blocks give a function of `a - b`, mixed ones of `a + b`; check both for `p ≤ q`. -/
def check : Bool :=
  (List.range 4).all fun p => (List.range 4).all fun q => decide (q < p) ||
    (List.range 47).all fun d =>
      ((List.range 4).map fun r => if (p = r ↔ q = r) then corr p q r d else 0).sum
        == (if p = q ∧ d = 0 then 188 else 0) &&
      ((List.range 4).map fun r => if (p = r ↔ q = r) then 0 else corr p q r d).sum == 0

theorem check_eq : check = true := by decide +kernel

theorem sum_range_list (f : ℕ → ℤ) (n : ℕ) :
    ((List.range n).map f).sum = ∑ k ∈ Finset.range n, f k := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem corr_fin (p q r : Fin 4) (x : Fin 47) :
    corr p q r x = ∑ c : Fin 47, W p r (c + if p = r then 0 else x : Fin 47) *
      W q r (c + if p = r then x else 0 : Fin 47) := by
  rw [corr, sum_range_list, Finset.sum_range]
  refine Finset.sum_congr rfl fun c _ => ?_
  have hc := c.isLt
  by_cases h : p = r <;> simp [h, Fin.val_add, Nat.mod_eq_of_lt hc, Fin.val_inj]

theorem row_r (p q r : Fin 4) (a b : Fin 47) :
    ∑ c : Fin 47, H (p, a) (r, c) * H (q, b) (r, c) =
      corr p q r ((if (p = r ↔ q = r) then a - b else a + b : Fin 47) : ℕ) := by
  rw [corr_fin]
  simp only [H]
  by_cases hp : p = r <;> by_cases hq : q = r <;> simp only [hp, hq, if_true, if_false] <;>
    simp only [iff_true, iff_false, not_true, if_false, add_zero]
  · rw [← Equiv.sum_comp (Equiv.addRight a)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Equiv.coe_addRight]; congr 2 <;> congr 1 <;> abel
  · rw [← Equiv.sum_comp (Equiv.addRight a)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Equiv.coe_addRight]; congr 2 <;> congr 1 <;> abel
  · rw [← Equiv.sum_comp (Equiv.addRight b)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Equiv.coe_addRight]; congr 2 <;> congr 1 <;> abel
  · rw [← Equiv.sum_comp (Equiv.subRight b)]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Equiv.subRight_apply]; congr 2 <;> congr 1 <;> abel

theorem list_fin4 (f : ℕ → ℤ) : ((List.range 4).map f).sum = ∑ r : Fin 4, f r := by
  rw [sum_range_list, Finset.sum_range]

theorem gram_le (p q : Fin 4) (a b : Fin 47) (hpq : p ≤ q) :
    ∑ z, H (p, a) z * H (q, b) z = if (p, a) = (q, b) then 188 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [row_r]
  have hsplit : ∀ r : Fin 4, corr p q r ((if (p = r ↔ q = r) then a - b else a + b : Fin 47) : ℕ) =
      (if ((p : ℕ) = r ↔ (q : ℕ) = r) then corr p q r ((a - b : Fin 47) : ℕ) else 0) +
      (if ((p : ℕ) = r ↔ (q : ℕ) = r) then 0 else corr p q r ((a + b : Fin 47) : ℕ)) := by
    intro r
    simp only [Fin.val_inj]
    split_ifs <;> simp
  rw [Finset.sum_congr rfl fun r _ => hsplit r, Finset.sum_add_distrib]
  rw [← list_fin4 (fun r => if ((p : ℕ) = r ↔ (q : ℕ) = r) then corr p q r ((a - b : Fin 47) : ℕ) else 0),
    ← list_fin4 (fun r => if ((p : ℕ) = r ↔ (q : ℕ) = r) then 0 else corr p q r ((a + b : Fin 47) : ℕ))]
  have h := check_eq
  simp only [check, List.all_eq_true, List.mem_range, Bool.or_eq_true, decide_eq_true_eq,
    Bool.and_eq_true, beq_iff_eq] at h
  have hnot : ¬ (q : ℕ) < p := not_lt.mpr hpq
  have h1 := ((h p p.isLt q q.isLt).resolve_left hnot ((a - b : Fin 47) : ℕ) (a - b).isLt).1
  have h2 := ((h p p.isLt q q.isLt).resolve_left hnot ((a + b : Fin 47) : ℕ) (a + b).isLt).2
  rw [h1, h2, add_zero]
  have : ((p : ℕ) = q ∧ ((a - b : Fin 47) : ℕ) = 0) ↔ (p, a) = (q, b) := by
    rw [Prod.mk.injEq, Fin.val_inj, ← Fin.val_zero 47, Fin.val_inj, sub_eq_zero]
  simp only [this]

theorem H_gram (x y : Fin 4 × Fin 47) :
    ∑ z, H x z * H y z = if x = y then 188 else 0 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨q, b⟩ := y
  rcases le_total p q with hpq | hqp
  · exact gram_le p q a b hpq
  · rw [Finset.sum_congr rfl fun z _ => mul_comm (H (p, a) z) (H (q, b) z), gram_le q p b a hqp]
    simp only [eq_comm]

theorem H_pm (x y : Fin 4 × Fin 47) : H x y = 1 ∨ H x y = -1 := by
  simp only [H, W]
  split_ifs <;> simp

end Hadamard188

open Hadamard188 in
theorem hadamard188_gram :
    ∃ M : Matrix (Fin (4 * 47)) (Fin (4 * 47)) ℝ,
      (∀ i j, M i j ∈ ({1, -1} : Finset ℝ)) ∧
      M * Mᵀ = ((4 * 47 : ℕ) : ℝ) • (1 : Matrix (Fin (4 * 47)) (Fin (4 * 47)) ℝ) := by
  let e := (finProdFinEquiv : Fin 4 × Fin 47 ≃ Fin (4 * 47))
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
    ∃ M : Matrix (Fin (4 * 47)) (Fin (4 * 47)) ℝ,
      (∀ i j, M i j ∈ ({1, -1} : Finset ℝ)) ∧
      |M.det| = ((4 * 47 : ℕ) : ℝ) ^ (((4 * 47 : ℕ) : ℝ) / 2) := by
  obtain ⟨M, hpm, hM⟩ := hadamard188_gram
  refine ⟨M, hpm, ?_⟩
  have hdet : M.det ^ 2 = ((188 : ℝ) ^ 94) ^ 2 := by
    have := congrArg Matrix.det hM
    rw [det_mul, det_transpose, det_smul, det_one, Fintype.card_fin] at this
    rw [sq, this]; norm_num
  have hrhs : ((4 * 47 : ℕ) : ℝ) ^ (((4 * 47 : ℕ) : ℝ) / 2) = (188 : ℝ) ^ 94 := by
    rw [show (((4 * 47 : ℕ) : ℝ) / 2) = ((94 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    norm_num
  rw [hrhs]
  rw [← sq_abs] at hdet
  exact (pow_left_inj₀ (abs_nonneg _) (by positivity) two_ne_zero).mp hdet
