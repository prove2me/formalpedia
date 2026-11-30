-- Prove2me | solution 1 for LeeYangGap.SpectralGap.trotterPartition_eval
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T03:19:57.480769+00:00
-- url     : https://prove2.me/submissions/acf8b4f5-f1b3-4c85-af4d-64eebca062b9

import Mathlib
import Definitions.hex_47.hex_9a.Def_LeeYangGap_SpectralGap_LYTools
open scoped BigOperators Matrix Matrix.Norms.L2Operator ComplexOrder
set_option autoImplicit false
noncomputable section
open LeeYangGap.SpectralGap

theorem PE_ofFn_prod_apply {ι : Type*} [Fintype ι] [DecidableEq ι] :
    ∀ (M : ℕ) (A : Fin (M+1) → Matrix ι ι ℂ) (i j : ι),
    (List.ofFn A).prod i j = ∑ x : Fin (M+1) → ι, (if x 0 = i then (1:ℂ) else 0) *
      ∏ m : Fin (M+1), A m (x m) (if h : m.val + 1 < M + 1 then x ⟨m.val+1, h⟩ else j) := by
  intro M
  induction M with
  | zero =>
    intro A i j
    rw [← (Equiv.funUnique (Fin 1) ι).symm.sum_comp]
    simp [Finset.sum_ite_eq']
  | succ M ih =>
    intro A i j
    rw [List.ofFn_succ, List.prod_cons, Matrix.mul_apply]
    simp_rw [ih (fun m => A m.succ)]
    rw [← (Fin.consEquiv (fun _ : Fin (M+2) => ι)).sum_comp, Fintype.sum_prod_type]
    simp only [Fin.consEquiv_apply, Fin.cons_zero, Fin.prod_univ_succ (n := M+1)]
    have h2 : ∀ (x : Fin (M+1) → ι) (m : Fin (M+1)), (if h : (m.succ : Fin (M+2)).val + 1 < M + 1 + 1 then
          (Fin.cons i x : Fin (M+2) → ι) ⟨(m.succ : Fin (M+2)).val + 1, h⟩ else j) =
          (if h : m.val + 1 < M + 1 then x ⟨m.val+1, h⟩ else j) := by
      intro x m
      by_cases hm : m.val + 1 < M + 1
      · rw [dif_pos (by simp; omega), dif_pos hm]
        have : (⟨(m.succ : Fin (M+2)).val + 1, by simp; omega⟩ : Fin (M+2)) =
          (⟨m.val+1, hm⟩ : Fin (M+1)).succ := by ext; simp
        rw [this, Fin.cons_succ]
      · rw [dif_neg (by simp; omega), dif_neg hm]
    have h1 : ∀ (x : Fin (M+1) → ι), (if h : (0 : Fin (M+2)).val + 1 < M + 1 + 1 then
          (Fin.cons i x : Fin (M+2) → ι) ⟨(0:Fin (M+2)).val + 1, h⟩ else j) = x 0 := by
      intro x
      rw [dif_pos (by simp)]
      exact Fin.cons_one _ _
    conv_rhs => rw [Finset.sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
    simp only [if_true, one_mul, Fin.cons_succ, h1, h2]
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    rw [Finset.sum_eq_single (x 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
    simp

theorem PE_trace_ofFn {ι : Type*} [Fintype ι] [DecidableEq ι] (M : ℕ)
    (A : Fin (M+1) → Matrix ι ι ℂ) :
    Matrix.trace (List.ofFn A).prod =
      ∑ x : Fin (M+1) → ι, ∏ m : Fin (M+1), A m (x m) (x (nextLayer m)) := by
  rw [Matrix.trace]
  simp only [Matrix.diag_apply]
  simp_rw [PE_ofFn_prod_apply M A]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [Finset.sum_eq_single (x 0) (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
  simp only [if_true, one_mul]
  refine Finset.prod_congr rfl (fun m _ => ?_)
  congr 1
  by_cases hm : m.val + 1 < M + 1
  · rw [dif_pos hm]; congr 1; ext; simp [nextLayer, Nat.mod_eq_of_lt hm]
  · rw [dif_neg hm]; congr 1; ext
    have : m.val + 1 = M + 1 := by omega
    simp [nextLayer, this]

theorem PE_list_cyc {X : Type*} {R : Type*} [Monoid R] (P : R) (f : X → R) :
    ∀ l : List X, (l.map (fun a => P * f a)).prod * P = P * (l.map (fun a => f a * P)).prod
  | [] => by simp
  | a :: l => by
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, PE_list_cyc P f l]
    simp only [mul_assoc]

theorem PE_trace_cyc {ι : Type*} [Fintype ι] [DecidableEq ι] {X : Type*}
    (P : Matrix ι ι ℂ) (f : X → Matrix ι ι ℂ) (l : List X) :
    Matrix.trace (l.map (fun a => P * f a)).prod = Matrix.trace (l.map (fun a => f a * P)).prod := by
  cases l with
  | nil => simp
  | cons a l =>
    simp only [List.map_cons, List.prod_cons]
    rw [mul_assoc, Matrix.trace_mul_comm, mul_assoc, PE_list_cyc P f l, ← mul_assoc]

theorem PE_eval {n : ℕ} (B : LeeYangGap.SpectralGap.System n) (β : ℝ) (M : ℕ) (hM : 1 ≤ M)
    (y : LayerVariables n M) :
    trotterPartition B β M y = MvPolynomial.eval y (partitionPolynomial B β M) := by
  obtain ⟨M, rfl⟩ : ∃ M', M = M' + 1 := ⟨M - 1, by omega⟩
  unfold trotterPartition partitionPolynomial
  simp only []
  set L := layerL B (stepSize β (M+1))
  have h1 : (List.ofFn (fun m : Fin (M+1) => L * layerD y m * Lᴴ)) =
      (List.finRange (M+1)).map (fun m => L * (layerD y m * Lᴴ)) := by
    rw [List.ofFn_eq_map]; simp [mul_assoc]
  rw [h1, PE_trace_cyc, ← List.ofFn_eq_map, PE_trace_ofFn]
  simp only [map_sum, map_prod, map_mul, MvPolynomial.eval_C, map_pow, MvPolynomial.eval_X]
  refine Finset.sum_congr rfl (fun x _ => Finset.prod_congr rfl (fun m _ => ?_))
  rw [mul_assoc, layerD, Matrix.diagonal_mul, mul_comm]

theorem solution {n : ℕ} (B : System n) (β : ℝ) (M : ℕ) (hM : 1 ≤ M)
    (y : LayerVariables n M) :
    trotterPartition B β M y = MvPolynomial.eval y (partitionPolynomial B β M) :=
  PE_eval B β M hM y
