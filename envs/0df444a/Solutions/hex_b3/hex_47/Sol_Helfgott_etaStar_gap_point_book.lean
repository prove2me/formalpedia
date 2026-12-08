-- Prove2me | solution 1 for Helfgott.etaStar_gap_point_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-08T12:47:55.98894+00:00
-- url     : https://prove2.me/submissions/e46488e9-6bba-402b-a993-769a6b88f2dd

import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
import Mathlib.Tactic
open MeasureTheory
open Helfgott

theorem solution (x : ℝ) (hx : (49 : ℝ) * 10 ^ 25 ≤ x)
    (α : AddCircle (1 : ℝ))
    (h1 : α ∈ majorArcs 8 150000 (x / 49))
    (h2 : α ∉ majorArcs 8 150000 x) :
    ∃ (q : ℕ) (a : ℤ), 1 ≤ q ∧ (q : ℝ) ≤ 300000 ∧ IsCoprime a (q : ℤ) ∧
      dist α (((a : ℝ) / (q : ℝ)) : AddCircle (1 : ℝ)) * (x / 49) < 8 * 150000 / (q : ℝ) := by
  have hy : (0 : ℝ) < x / 49 := by
    rw [lt_div_iff₀ (by norm_num)]
    nlinarith
  have hyne : (x / 49 : ℝ) ≠ 0 := ne_of_gt hy
  simp only [majorArcs, Set.mem_setOf_eq] at h1
  obtain ⟨q, a, hq0, haq, hcop, hodd | heven⟩ := h1
  · obtain ⟨hqo, hqr, hdist⟩ := hodd
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    refine ⟨q, (a : ℤ), hq0, ?_, ?_, ?_⟩
    · have hqle : (q : ℝ) ≤ 150000 := by exact_mod_cast hqr
      linarith
    · rw [Int.isCoprime_iff_nat_coprime]
      simpa using hcop
    · have hcast : (((a : ℤ) : ℝ)) = (a : ℝ) := by push_cast; ring
      rw [hcast]
      have hstep : dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) * (x / 49) <
          (8 * 150000 / (2 * (q : ℝ) * (x / 49))) * (x / 49) :=
        mul_lt_mul_of_pos_right hdist hy
      have hEq : (8 * 150000 / (2 * (q : ℝ) * (x / 49))) * (x / 49) =
          4 * 150000 / (q : ℝ) := by
        field_simp [hyne, hqne]
        ring
      have hlt : (4 * 150000 / (q : ℝ)) < 8 * 150000 / (q : ℝ) := by
        have := mul_lt_mul_of_pos_right (by norm_num : (4 : ℝ) < 8)
          (by positivity : (0 : ℝ) < 150000 / (q : ℝ))
        field_simp at this ⊢
        linarith
      calc dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) * (x / 49)
          < (8 * 150000 / (2 * (q : ℝ) * (x / 49))) * (x / 49) := hstep
        _ = 4 * 150000 / (q : ℝ) := hEq
        _ < 8 * 150000 / (q : ℝ) := hlt
  · obtain ⟨hqe, hqr, hdist⟩ := heven
    have hqpos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq0
    have hqne : (q : ℝ) ≠ 0 := ne_of_gt hqpos
    refine ⟨q, (a : ℤ), hq0, ?_, ?_, ?_⟩
    · have hqle : (q : ℝ) ≤ 2 * 150000 := by exact_mod_cast hqr
      linarith
    · rw [Int.isCoprime_iff_nat_coprime]
      simpa using hcop
    · have hcast : (((a : ℤ) : ℝ)) = (a : ℝ) := by push_cast; ring
      rw [hcast]
      have hstep : dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) * (x / 49) <
          (8 * 150000 / ((q : ℝ) * (x / 49))) * (x / 49) :=
        mul_lt_mul_of_pos_right hdist hy
      have hEq : (8 * 150000 / ((q : ℝ) * (x / 49))) * (x / 49) = 8 * 150000 / (q : ℝ) := by
        field_simp [hyne, hqne]
      calc dist α ((a : ℝ) / (q : ℝ) : AddCircle (1 : ℝ)) * (x / 49)
          < (8 * 150000 / ((q : ℝ) * (x / 49))) * (x / 49) := hstep
        _ = 8 * 150000 / (q : ℝ) := hEq
