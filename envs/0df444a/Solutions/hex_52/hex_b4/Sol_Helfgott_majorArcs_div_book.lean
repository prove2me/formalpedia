-- Prove2me | solution 1 for Helfgott.majorArcs_div_book
-- status  : ACCEPTED   (prove)
-- author  : @Barry_Wu
-- created : 2026-12-07T16:15:44.707489+00:00
-- url     : https://prove2.me/submissions/99173dd2-d8a6-4560-89d4-4a301a114edf

import Mathlib
import Definitions.hex_d8.hex_f2.Def_Helfgott_ArcCounting
open MeasureTheory Set Finset
open scoped BigOperators
open Helfgott

open MeasureTheory Set Finset
open scoped BigOperators
open Helfgott

theorem solution (δ₀ : ℝ) (r : ℕ) (x c : ℝ) :
    majorArcs δ₀ r (x / c) = majorArcs (δ₀ * c) r x := by
  ext α
  simp only [majorArcs, Set.mem_setOf_eq]
  constructor
  · rintro ⟨q, a, hq, ha, hc, h⟩
    rcases h with ⟨ho, hr, hlt⟩ | ⟨he, hr, hlt⟩
    · refine ⟨q, a, hq, ha, hc, Or.inl ⟨ho, hr, ?_⟩⟩
      have e : δ₀ * (r : ℝ) / (2 * (q : ℝ) * (x / c)) = δ₀ * c * (r : ℝ) / (2 * (q : ℝ) * x) := by
        field_simp
      rw [e] at hlt
      exact hlt
    · refine ⟨q, a, hq, ha, hc, Or.inr ⟨he, hr, ?_⟩⟩
      have e : δ₀ * (r : ℝ) / ((q : ℝ) * (x / c)) = δ₀ * c * (r : ℝ) / ((q : ℝ) * x) := by
        field_simp
      rw [e] at hlt
      exact hlt
  · rintro ⟨q, a, hq, ha, hc, h⟩
    rcases h with ⟨ho, hr, hlt⟩ | ⟨he, hr, hlt⟩
    · refine ⟨q, a, hq, ha, hc, Or.inl ⟨ho, hr, ?_⟩⟩
      have e : δ₀ * c * (r : ℝ) / (2 * (q : ℝ) * x) = δ₀ * (r : ℝ) / (2 * (q : ℝ) * (x / c)) := by
        field_simp
      rw [e] at hlt
      exact hlt
    · refine ⟨q, a, hq, ha, hc, Or.inr ⟨he, hr, ?_⟩⟩
      have e : δ₀ * c * (r : ℝ) / ((q : ℝ) * x) = δ₀ * (r : ℝ) / ((q : ℝ) * (x / c)) := by
        field_simp
      rw [e] at hlt
      exact hlt
