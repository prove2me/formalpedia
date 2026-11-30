-- Prove2me | solution 1 for NullConeGravity.four_displacement_readout_stability
-- status  : ACCEPTED   (prove)
-- author  : @scuba8684
-- created : 2026-11-30T00:55:48.798731+00:00
-- url     : https://prove2.me/submissions/778182a7-721b-441f-b96f-6579a0a54bf3

import Mathlib

open Filter
open scoped Topology InnerProductSpace

section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private theorem four_leg_stability (A B C D E F G I : H ≃ₗᵢ[ℂ] H) (x : H) :
    ‖A (B (C (D x))) - E (F (G (I x)))‖ ≤
      ‖D x - I x‖ + ‖C (I x) - G (I x)‖ +
        ‖B (G (I x)) - F (G (I x))‖ + ‖A (F (G (I x))) - E (F (G (I x)))‖ := by
  have h₁ : ‖C (D x) - G (I x)‖ ≤ ‖D x - I x‖ + ‖C (I x) - G (I x)‖ := by
    calc
      _ ≤ ‖C (D x) - C (I x)‖ + ‖C (I x) - G (I x)‖ := by
        simpa only [dist_eq_norm] using dist_triangle (C (D x)) (C (I x)) (G (I x))
      _ = _ := by rw [← map_sub, norm_map]
  have h₂ : ‖B (C (D x)) - F (G (I x))‖ ≤
      ‖D x - I x‖ + ‖C (I x) - G (I x)‖ + ‖B (G (I x)) - F (G (I x))‖ := by
    calc
      _ ≤ ‖B (C (D x)) - B (G (I x))‖ + ‖B (G (I x)) - F (G (I x))‖ := by
        simpa only [dist_eq_norm] using
          dist_triangle (B (C (D x))) (B (G (I x))) (F (G (I x)))
      _ ≤ _ := by rw [← map_sub, norm_map]; exact add_le_add h₁ le_rfl
  calc
    _ ≤ ‖A (B (C (D x))) - A (F (G (I x)))‖ + ‖A (F (G (I x))) - E (F (G (I x)))‖ := by
      simpa only [dist_eq_norm] using
        dist_triangle (A (B (C (D x)))) (A (F (G (I x)))) (E (F (G (I x))))
    _ ≤ _ := by rw [← map_sub, norm_map]; exact add_le_add h₂ le_rfl

/-- Separate recovery of the input column from the loop error on the
known comparison column. -/
private theorem loop_readout_stability (U V : H ≃ₗᵢ[ℂ] H) (x y : H) :
    ‖⟪x, U x⟫_ℂ - ⟪y, V y⟫_ℂ‖ ≤
      (‖x‖ + ‖y‖) * ‖x - y‖ + ‖y‖ * ‖U y - V y‖ := by
  have hsplit : ⟪x, U x⟫_ℂ - ⟪y, V y⟫_ℂ =
      (⟪x - y, U x⟫_ℂ + ⟪y, U (x - y)⟫_ℂ) + ⟪y, U y - V y⟫_ℂ := by
    rw [inner_sub_left, map_sub, inner_sub_right, inner_sub_right]
    ring
  rw [hsplit]
  calc
    _ ≤ ‖⟪x - y, U x⟫_ℂ‖ + ‖⟪y, U (x - y)⟫_ℂ‖ + ‖⟪y, U y - V y⟫_ℂ‖ :=
      (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
    _ ≤ ‖x - y‖ * ‖U x‖ + ‖y‖ * ‖U (x - y)‖ + ‖y‖ * ‖U y - V y‖ :=
      add_le_add (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
        (norm_inner_le_norm _ _)
    _ = _ := by rw [norm_map, norm_map]; ring


end

theorem solution {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B C D E F G J : H ≃ₗᵢ[ℂ] H) (x y : H) :
    ‖inner ℂ x (A (B (C (D x)))) - inner ℂ y (E (F (G (J y))))‖ ≤
      (‖x‖ + ‖y‖) * ‖x - y‖ + ‖y‖ *
        (‖D y - J y‖ + ‖C (J y) - G (J y)‖ +
          ‖B (G (J y)) - F (G (J y))‖ +
          ‖A (F (G (J y))) - E (F (G (J y)))‖) := by
  have readout := loop_readout_stability (D.trans (C.trans (B.trans A)))
    (J.trans (G.trans (F.trans E))) x y
  have motion := four_leg_stability A B C D E F G J y
  exact readout.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left motion (norm_nonneg y)))
