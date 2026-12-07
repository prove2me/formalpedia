-- Prove2me | solution 1 for Kyprianou.Ch10.Bridges.shifted_dyadic_clock_slice_measurable
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-06T22:19:24.560434+00:00
-- url     : https://prove2.me/submissions/bec57f7d-7a68-4ae1-8dd3-cd205737fddc

import Theorems.hex_25.hex_05.Thm_Kyprianou_Ch10_Bridges_closed_clock_cutoff_measurable_in_later_history
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order
import Mathlib.Tactic.Positivity

open MeasureTheory Set Filter
open scoped NNReal ENNReal Topology Function
set_option autoImplicit false
open Kyprianou.Ch10.Bridges

theorem solution
    {Ω : Type*} (F : ℝ≥0 → MeasurableSpace Ω) (hF : Monotone F)
    (σ : Ω → ℝ≥0∞)
    (hσ : ∀ t : ℝ≥0, MeasurableSet[F t] {w | σ w < (t : ℝ≥0∞)})
    (N : ℝ≥0) (n j : ℕ) :
    MeasurableSet[F (((j : ℝ≥0) + 1) / (2 : ℝ≥0)^n)]
      ({w | σ w ≤ (N : ℝ≥0∞)} ∩
        {w | Nat.ceil ((σ w).toNNReal * (2 : ℝ≥0)^n) = j}) := by
  let d (k : ℕ) : ℝ≥0 := (k : ℝ≥0) / (2 : ℝ≥0)^n
  let r : ℝ≥0 := ((j : ℝ≥0)+1) / (2 : ℝ≥0)^n
  let B (k : ℕ) := {w | σ w ≤ ((min N (d k) : ℝ≥0) : ℝ≥0∞)}
  have hDj : d j < r := by
    exact div_lt_div_of_pos_right (lt_add_one _) (by positivity)
  have hCut (k : ℕ) (hk : k ≤ j) : MeasurableSet[F r] (B k) := by
    have hdk : d k ≤ d j := div_le_div_of_nonneg_right (by exact_mod_cast hk) (by positivity)
    exact closed_clock_cutoff_measurable_in_later_history F hF σ hσ _
      (r : ℝ≥0) ((min_le_right _ _).trans_lt (hdk.trans_lt hDj))
  have hB (w : Ω) (k : ℕ) : w ∈ B k ↔
      σ w ≤ (N : ℝ≥0∞) ∧ Nat.ceil ((σ w).toNNReal * (2 : ℝ≥0)^n) ≤ k := by
    change σ w ≤ ((min N (d k) : ℝ≥0) : ℝ≥0∞) ↔ _
    rw [ENNReal.coe_min, le_min_iff]
    constructor
    · rintro ⟨hN,hd⟩
      have hnn : (σ w).toNNReal ≤ d k := by
        simpa using ENNReal.toNNReal_mono ENNReal.coe_ne_top hd
      exact ⟨hN, Nat.ceil_le.mpr ((le_div_iff₀ (by positivity)).mp hnn)⟩
    · rintro ⟨hN,hceil⟩
      have hfin := ne_top_of_le_ne_top ENNReal.coe_ne_top hN
      have hnn : (σ w).toNNReal ≤ d k :=
        (le_div_iff₀ (by positivity)).mpr (Nat.ceil_le.mp hceil)
      exact ⟨hN, by
        rw [← ENNReal.coe_toNNReal hfin, ENNReal.coe_le_coe]
        exact hnn⟩
  cases j with
  | zero =>
    have hEq : {w | σ w ≤ (N : ℝ≥0∞)} ∩
        {w | Nat.ceil ((σ w).toNNReal * (2 : ℝ≥0)^n) = 0} = B 0 := by
      ext w
      rw [hB]
      simp
    rw [hEq]
    exact hCut 0 le_rfl
  | succ j =>
    have hEq : {w | σ w ≤ (N : ℝ≥0∞)} ∩
        {w | Nat.ceil ((σ w).toNNReal * (2 : ℝ≥0)^n) = j + 1} = B (j+1) \ B j := by
      ext w
      simp only [mem_inter_iff, mem_diff, mem_ofPred_eq, hB]
      by_cases hN : σ w ≤ (N : ℝ≥0∞)
      · simp only [hN, true_and]
        omega
      · simp [hN]
    rw [hEq]
    exact (hCut (j+1) le_rfl).diff (hCut j (Nat.le_succ j))
