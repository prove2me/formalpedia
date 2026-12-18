-- Prove2me | solution 1 for OnlineSelfishLB.theorem_3
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T23:12:47.87311+00:00
-- url     : https://prove2.me/submissions/92f1ab7d-9e5c-48a4-82e4-485b0303a60f

import Mathlib
import Definitions.hex_fd.hex_6f.Def_OnlineSelfishLB_Model
import Definitions.hex_0d.hex_19.Def_OnlineSelfishLB_Unrelated
import Definitions.hex_e6.hex_4a.Def_AlgMechDesign_MinWork_Mechanism
import Theorems.hex_b7.hex_91.Thm_AlgMechDesign_MinWork_minwork_strongly_truthful
import Theorems.hex_7f.hex_73.Thm_AlgMechDesign_MinWork_makespan_le_sum_minTime
import Theorems.hex_88.hex_61.Thm_AlgMechDesign_MinWork_sum_minTime_le_n_makespan

open Finset AlgMechDesign.MinWork OnlineSelfishLB

namespace Thm3Aux

theorem winner_min {m k : ℕ} [NeZero m] (d : Fin m → Fin k → ℝ) (j : Fin k) (i' : Fin m) :
    d (alg2Winner d j) j ≤ d i' j := by
  classical
  unfold alg2Winner
  have := Finset.min'_mem (univ.filter (fun i => ∀ i', d i j ≤ d i' j))
    (by
      obtain ⟨i, -, hi⟩ := Finset.exists_min_image univ (fun i => d i j) univ_nonempty
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun i' => hi i' (Finset.mem_univ _)⟩⟩)
  exact (Finset.mem_filter.mp this).2 i'

theorem isMinWork {m k : ℕ} [NeZero m] : IsMinWorkAlloc (alg2Alloc (m := m) (k := k)) :=
  fun d j i' => winner_min d j i'

theorem pay_eq {m k : ℕ} [NeZero m] (hm : 2 ≤ m) :
    (alg2Pay : (Fin m → Fin k → ℝ) → Fin m → ℝ) = minWorkPay hm alg2Alloc := by
  classical
  funext d i
  unfold alg2Pay minWorkPay
  apply Finset.sum_congr rfl
  intro j hj
  have hw : alg2Winner d j = i := (Finset.mem_filter.mp hj).2
  unfold alg2Price secondBest
  rw [dif_pos (by rw [hw]; exact erase_nonempty hm i)]
  exact Finset.inf'_congr _ (by rw [hw]) (fun _ _ => rfl)

theorem sum_load {m k : ℕ} (t : Fin m → Fin k → ℝ) (x : Fin k → Fin m) :
    ∑ i, AlgMechDesign.MinWork.load t x i = ∑ j, t (x j) j := by
  classical
  unfold AlgMechDesign.MinWork.load
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_ite_eq]
  simp

theorem load_nonneg {m k : ℕ} (t : Fin m → Fin k → ℝ) (ht : IsType t) (x : Fin k → Fin m)
    (i : Fin m) : 0 ≤ AlgMechDesign.MinWork.load t x i :=
  Finset.sum_nonneg fun j _ => (ht i j).le

/-- `‖v‖_q ≤ ‖v‖_1` for a nonnegative vector and `q ≥ 1`. -/
theorem lq_le_sum {m : ℕ} (q : ℝ) (hq : 1 ≤ q) (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) :
    lqNorm q v ≤ ∑ i, v i := by
  unfold lqNorm
  set S := ∑ i, v i with hS
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun i _ => hv i
  have h1 : ∑ i, |v i| ^ q ≤ S ^ q := by
    have : ∀ i, |v i| ^ q ≤ v i * S ^ (q - 1) := by
      intro i
      rw [abs_of_nonneg (hv i)]
      have hvi : v i ≤ S := Finset.single_le_sum (fun i _ => hv i) (Finset.mem_univ i)
      rcases (hv i).eq_or_lt with h | h
      · rw [← h, Real.zero_rpow (by linarith)]; simp
      · calc v i ^ q = v i * v i ^ (q - 1) := by
              rw [← Real.rpow_one_add' h.le (by linarith)]; congr 1; ring
          _ ≤ v i * S ^ (q - 1) := by
              apply mul_le_mul_of_nonneg_left _ h.le
              exact Real.rpow_le_rpow h.le hvi (by linarith)
    calc ∑ i, |v i| ^ q ≤ ∑ i, v i * S ^ (q - 1) := Finset.sum_le_sum fun i _ => this i
      _ = S * S ^ (q - 1) := by rw [← Finset.sum_mul]
      _ = S ^ q := by
          rcases hS0.eq_or_lt with h | h
          · rw [← h, zero_mul, Real.zero_rpow (by linarith)]
          · rw [← Real.rpow_one_add' h.le (by linarith)]; congr 1; ring
  calc (∑ i, |v i| ^ q) ^ (1 / q) ≤ (S ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (Finset.sum_nonneg fun i _ => by positivity) h1 (by positivity)
    _ = S := by rw [← Real.rpow_mul hS0, mul_one_div_cancel (by linarith), Real.rpow_one]

/-- `‖v‖_1 ≤ m^{1-1/q} ‖v‖_q` for a nonnegative vector and `q ≥ 1`. -/
theorem sum_le_lq {m : ℕ} (q : ℝ) (hq : 1 ≤ q) (v : Fin m → ℝ) (hv : ∀ i, 0 ≤ v i) :
    ∑ i, v i ≤ (m : ℝ) ^ (1 - 1 / q) * lqNorm q v := by
  unfold lqNorm
  have hS0 : 0 ≤ ∑ i, v i := Finset.sum_nonneg fun i _ => hv i
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (s := (univ : Finset (Fin m))) (f := v) hq
    (fun i _ => hv i)
  simp only [Finset.card_univ, Fintype.card_fin] at h
  have habs : ∑ i, |v i| ^ q = ∑ i, v i ^ q :=
    Finset.sum_congr rfl fun i _ => by rw [abs_of_nonneg (hv i)]
  rw [habs]
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hT0 : 0 ≤ ∑ i, v i ^ q := Finset.sum_nonneg fun i _ => by have := hv i; positivity
  calc ∑ i, v i = ((∑ i, v i) ^ q) ^ (1 / q) := by
        rw [← Real.rpow_mul hS0, mul_one_div_cancel (by linarith), Real.rpow_one]
    _ ≤ ((m : ℝ) ^ (q - 1) * ∑ i, v i ^ q) ^ (1 / q) :=
        Real.rpow_le_rpow (by positivity) h (by positivity)
    _ = (m : ℝ) ^ (1 - 1 / q) * (∑ i, v i ^ q) ^ (1 / q) := by
        rw [Real.mul_rpow (by positivity) hT0, ← Real.rpow_mul hm0]
        congr 2
        field_simp

end Thm3Aux

open Thm3Aux in
theorem solution (m k : ℕ) [NeZero m] (hm : 2 ≤ m) :
    AlgMechDesign.MinWork.IsTruthful (alg2Alloc (m := m) (k := k)) alg2Pay ∧
      (∀ t : Fin m → Fin k → ℝ, AlgMechDesign.MinWork.IsType t → ∀ y : Fin k → Fin m,
        AlgMechDesign.MinWork.makespan t (alg2Alloc t) ≤
          (m : ℝ) * AlgMechDesign.MinWork.makespan t y) ∧
      ∀ q : ℝ, 1 ≤ q → ∀ t : Fin m → Fin k → ℝ, AlgMechDesign.MinWork.IsType t → ∀ y : Fin k → Fin m,
        lqNorm q (AlgMechDesign.MinWork.load t (alg2Alloc t)) ≤
          (m : ℝ) ^ (1 - 1 / q) * lqNorm q (AlgMechDesign.MinWork.load t y) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [pay_eq hm]
    exact (minwork_strongly_truthful hm alg2Alloc isMinWork).1
  · intro t ht y
    have h1 := makespan_le_sum_minTime alg2Alloc isMinWork t ht
    have h2 := sum_minTime_le_n_makespan t ht y
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    rw [one_div, inv_mul_le_iff₀ hm0] at h2
    linarith
  · intro q hq t ht y
    have hL := lq_le_sum q hq _ (load_nonneg t ht (alg2Alloc t))
    have hM := sum_le_lq q hq _ (load_nonneg t ht y)
    have hmid : ∑ i, AlgMechDesign.MinWork.load t (alg2Alloc t) i ≤
        ∑ i, AlgMechDesign.MinWork.load t y i := by
      rw [sum_load, sum_load]
      exact Finset.sum_le_sum fun j _ => winner_min t j (y j)
    linarith
