-- Prove2me | solution 1 for ChoresWMMS.gap_lp_sparse_solution
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T03:44:32.301449+00:00
-- url     : https://prove2.me/submissions/b5ed8fba-f1c6-45fe-b091-d4f98f011139

import Theorems.hex_c7.hex_26.Thm_ChoresWMMS_gap_vertex_support_bound

open Finset

theorem solution {n m : ℕ} (v : Fin n → Fin m → ℝ) (T : Fin n → ℝ) (elig : Fin n → Fin m → Prop)
    (hne : ∃ y : Fin n → Fin m → ℝ, (∀ i j, 0 ≤ y i j) ∧ (∀ i j, ¬ elig i j → y i j = 0) ∧
        (∀ j, ∑ i, y i j = 1) ∧ (∀ i, ∑ j, v i j * y i j ≤ T i)) :
    ∃ x : Fin n → Fin m → ℝ, ((∀ i j, 0 ≤ x i j) ∧ (∀ i j, ¬ elig i j → x i j = 0) ∧
        (∀ j, ∑ i, x i j = 1) ∧ (∀ i, ∑ j, v i j * x i j ≤ T i)) ∧
      (Finset.univ.filter (fun j => 2 ≤ (Finset.univ.filter (fun i => x i j ≠ 0)).card)).card ≤ n := by
  classical
  set P := {y : Fin n → Fin m → ℝ | (∀ i j, 0 ≤ y i j) ∧ (∀ i j, ¬ elig i j → y i j = 0) ∧
        (∀ j, ∑ i, y i j = 1) ∧ (∀ i, ∑ j, v i j * y i j ≤ T i)} with hP
  have hclosed : IsClosed P := by
    have e : P = (⋂ i, ⋂ j, {y : Fin n → Fin m → ℝ | 0 ≤ y i j}) ∩
        (⋂ i, ⋂ j, {y : Fin n → Fin m → ℝ | ¬ elig i j → y i j = 0}) ∩
        (⋂ j, {y : Fin n → Fin m → ℝ | ∑ i, y i j = 1}) ∩
        (⋂ i, {y : Fin n → Fin m → ℝ | ∑ j, v i j * y i j ≤ T i}) := by
      ext y; simp [hP, Set.mem_iInter, and_assoc]
    rw [e]
    refine ((IsClosed.inter (IsClosed.inter ?_ ?_) ?_)).inter ?_
    · exact isClosed_iInter fun i => isClosed_iInter fun j =>
        isClosed_le continuous_const (by fun_prop)
    · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      by_cases h : elig i j
      · simp [h]
      · simp only [h, not_false_eq_true, forall_const]
        exact isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun j => isClosed_eq (by fun_prop) continuous_const
    · exact isClosed_iInter fun i => isClosed_le (by fun_prop) continuous_const
  have hbdd : Bornology.IsBounded P := by
    rw [Metric.isBounded_iff_subset_closedBall 0]
    refine ⟨1, fun y hy => ?_⟩
    obtain ⟨h0, -, h1, -⟩ := hy
    rw [Metric.mem_closedBall, dist_zero_right]
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun i => ?_)
    refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr (fun j => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (h0 i j), ← h1 j]
    exact single_le_sum (f := fun i => y i j) (fun i _ => h0 i j) (mem_univ i)
  have hcomp : IsCompact P := Metric.isCompact_of_isClosed_isBounded hclosed hbdd
  obtain ⟨x, hx⟩ := hcomp.extremePoints_nonempty hne
  have hcard := ChoresWMMS.gap_vertex_support_bound v T elig x hx
  have hxP : x ∈ P := hx.1
  obtain ⟨hx0, -, hx1, -⟩ := hxP
  refine ⟨x, hx.1, ?_⟩
  set c : Fin m → ℕ := fun j => (univ.filter (fun i => x i j ≠ 0)).card with hc
  have hsupp : (univ.filter (fun p : Fin n × Fin m => x p.1 p.2 ≠ 0)).card = ∑ j, c j := by
    rw [card_eq_sum_ones, sum_filter, Fintype.sum_prod_type, sum_comm]
    refine sum_congr rfl (fun j _ => ?_)
    show _ = (univ.filter (fun i => x i j ≠ 0)).card
    rw [card_eq_sum_ones, sum_filter]
  have hc1 : ∀ j, 1 ≤ c j := by
    intro j
    rw [hc, Nat.one_le_iff_ne_zero, Ne, card_eq_zero, filter_eq_empty_iff]
    intro h
    have : ∑ i, x i j = 0 := sum_eq_zero (fun i _ => by have := h (mem_univ i); push Not at this; exact this)
    rw [hx1 j] at this; norm_num at this
  have hsum : m + (univ.filter (fun j => 2 ≤ c j)).card ≤ ∑ j, c j := by
    have : ∀ j, 1 + (if 2 ≤ c j then 1 else 0) ≤ c j := by
      intro j; have := hc1 j; split_ifs <;> omega
    calc m + (univ.filter (fun j => 2 ≤ c j)).card
        = ∑ j : Fin m, (1 + (if 2 ≤ c j then 1 else 0)) := by
          rw [sum_add_distrib, ← sum_filter, ← card_eq_sum_ones]; simp
      _ ≤ ∑ j, c j := sum_le_sum (fun j _ => this j)
  have hfin : (univ.filter (fun j => 2 ≤ c j)).card ≤ n := by omega
  exact hfin
