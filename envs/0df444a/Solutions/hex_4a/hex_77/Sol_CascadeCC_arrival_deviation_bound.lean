-- Prove2me | solution 1 for CascadeCC.arrival_deviation_bound
-- status  : ACCEPTED   (prove)
-- author  : @max
-- created : 2026-12-06T10:23:29.208171+00:00
-- url     : https://prove2.me/submissions/d66bf17b-10d9-4c18-ac46-acb3d058b565

import Mathlib
import Definitions.hex_d2.hex_a3.Def_CascadeCC_Analysis

open CascadeCC

lemma cc_filter_lt_succ {J : ℕ} (j j' : Fin J) (h : j'.1 = j.1 + 1) :
    Finset.univ.filter (fun i : Fin J => i < j') =
      insert j (Finset.univ.filter (fun i : Fin J => i < j)) := by
  ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, Fin.lt_def]; omega

lemma cc_filter_Ico_succ {J : ℕ} (i j j' : Fin J) (h : j'.1 = j.1 + 1) (hi : i ≤ j) :
    Finset.univ.filter (fun m : Fin J => i ≤ m ∧ m < j') =
      insert j (Finset.univ.filter (fun m : Fin J => i ≤ m ∧ m < j)) := by
  rw [Fin.le_iff_val_le_val] at hi
  ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff, Fin.lt_def, Fin.le_iff_val_le_val]; omega

lemma cc_arrival_succ {J : ℕ} (M : Instance J) (a : Fin J → ℝ) (j j' : Fin J)
    (h : j'.1 = j.1 + 1) :
    arrival M a j' = M.zeta j * (arrival M a j - arrival M a j * a j) := by
  unfold arrival
  rw [cc_filter_lt_succ j j' h, Finset.prod_insert (by simp)]
  ring

lemma cc_qRow_succ {J : ℕ} (M : Instance J) (j j' : Fin J) (h : j'.1 = j.1 + 1) :
    qRow M j' = M.zeta j * (qRow M j + 1) := by
  unfold qRow
  rw [cc_filter_lt_succ j j' h, Finset.sum_insert (by simp)]
  have hj : Finset.univ.filter (fun m : Fin J => j ≤ m ∧ m < j') = {j} := by
    ext m; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff, Fin.lt_def, Fin.le_iff_val_le_val]; omega
  rw [hj, Finset.prod_singleton, mul_add, mul_one, add_comm, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
  rw [cc_filter_Ico_succ i j j' h hi.le, Finset.prod_insert (by simp)]

lemma cc_qRow_nonneg {J : ℕ} (M : Instance J) (j : Fin J) : 0 ≤ qRow M j :=
  Finset.sum_nonneg fun _ _ => Finset.prod_nonneg fun m _ => (M.zeta_mem m).1.le

lemma cc_arrivalDev_zero {J : ℕ} (M : Instance J) (a δ : Fin J → ℝ) (j : Fin J) (h : j.1 = 0) :
    arrivalDev M a δ j = 0 := by
  have hf : Finset.univ.filter (fun i : Fin J => i < j) = ∅ := by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false, Fin.lt_def]; omega
  unfold arrivalDev arrival
  rw [h, hf]
  simp [hatArrival]

lemma cc_arrivalDev_succ {J : ℕ} (M : Instance J) (a δ : Fin J → ℝ) (j j' : Fin J)
    (h : j'.1 = j.1 + 1) :
    arrivalDev M a δ j' = M.zeta j * (arrivalDev M a δ j + δ j) := by
  unfold arrivalDev
  rw [cc_arrival_succ M a j j' h, h]
  simp only [hatArrival, j.2, dite_true, hatPurchase, purchase]
  ring

theorem solution {J : ℕ} (M : Instance J) (a δ : Fin J → ℝ) :
    (∀ j : Fin J, j.1 = 0 → arrivalDev M a δ j = 0) ∧
      (∀ j j' : Fin J, j'.1 = j.1 + 1 →
        arrivalDev M a δ j' = M.zeta j * (arrivalDev M a δ j + δ j)) ∧
      ∀ j, |arrivalDev M a δ j| ≤ Q M * ‖δ‖ := by
  refine ⟨cc_arrivalDev_zero M a δ, cc_arrivalDev_succ M a δ, ?_⟩
  have key : ∀ n (j : Fin J), j.1 = n → |arrivalDev M a δ j| ≤ qRow M j * ‖δ‖ := by
    intro n
    induction n with
    | zero =>
      intro j hj
      rw [cc_arrivalDev_zero M a δ j hj, abs_zero]
      exact mul_nonneg (cc_qRow_nonneg M j) (norm_nonneg _)
    | succ n ih =>
      intro j' hj'
      have hn : n < J := by omega
      set j : Fin J := ⟨n, hn⟩
      have h : j'.1 = j.1 + 1 := hj'
      rw [cc_arrivalDev_succ M a δ j j' h, cc_qRow_succ M j j' h, abs_mul,
        abs_of_pos (M.zeta_mem j).1]
      have h1 := ih j rfl
      have h2 : |δ j| ≤ ‖δ‖ := by
        have := norm_le_pi_norm δ j
        rwa [Real.norm_eq_abs] at this
      have hz := (M.zeta_mem j).1.le
      calc M.zeta j * |arrivalDev M a δ j + δ j|
          ≤ M.zeta j * (|arrivalDev M a δ j| + |δ j|) :=
            mul_le_mul_of_nonneg_left (abs_add_le _ _) hz
        _ ≤ M.zeta j * (qRow M j * ‖δ‖ + ‖δ‖) :=
            mul_le_mul_of_nonneg_left (add_le_add h1 h2) hz
        _ = M.zeta j * (qRow M j + 1) * ‖δ‖ := by ring
  intro j
  refine (key j.1 j rfl).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact le_ciSup (Set.finite_range _).bddAbove j
