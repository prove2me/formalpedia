-- Prove2me | solution 1 for Annulus.volume_line
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-29T21:24:51.233159+00:00
-- url     : https://prove2.me/submissions/ffcc6346-942d-4466-ac92-37395f23e8fd

module
public import Definitions.hex_57.hex_18.Def_PlanksLean_Overlap_EqualWidth
public import Definitions.hex_b2.hex_27.Def_PlanksLean_Overlap_Approx
public import Theorems.hex_88.hex_83.Thm_Annulus_volume_strip_inter_ball_le


set_option autoImplicit true
@[expose] public section
public section
open MeasureTheory Set Metric Real
open scoped ENNReal
noncomputable section
open Annulus
namespace Annulus
theorem _root_.solution (n : Plane) (hn : ‖n‖ = 1) (c : ℝ) : volume {x : Plane | inner ℝ x n = c} = 0 := by
  have h : {x : Plane | inner ℝ x n = c} = ⋃ m : ℕ, ({x : Plane | |inner ℝ x n - c| ≤ 0} ∩
      closedBall 0 m) := by
    ext x
    simp only [mem_setOf_eq, mem_iUnion, mem_inter_iff, mem_closedBall, dist_zero_right]
    constructor
    · intro hx
      obtain ⟨m, hm⟩ := exists_nat_ge ‖x‖
      exact ⟨m, by simp [hx], hm⟩
    · rintro ⟨m, hx, _⟩
      have := abs_nonneg (inner ℝ x n - c)
      have h0 : |inner ℝ x n - c| = 0 := le_antisymm hx this
      rw [abs_eq_zero, sub_eq_zero] at h0
      exact h0
  rw [h]
  refine measure_iUnion_null fun m => ?_
  refine le_antisymm ((volume_strip_inter_ball_le hn c 0 0 m).trans ?_) zero_le
  simp
end Annulus
