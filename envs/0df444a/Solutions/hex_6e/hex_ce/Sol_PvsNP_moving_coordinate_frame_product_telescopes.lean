-- Prove2me | solution 1 for PvsNP.moving_coordinate_frame_product_telescopes
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T19:55:26.637362+00:00
-- url     : https://prove2.me/submissions/70a7498b-eba9-4cb3-b608-58a7b6cee06f

import Mathlib

namespace PvsNP.MovingGaugeFeedback

/-- A time-dependent choice of frame cancels between adjacent factors. -/
theorem telescope {S : Type*} [Monoid S]
    (frame : ℕ → Sˣ) (action : ℕ → S) (start count : ℕ) :
    ((List.range' start count).map fun t =>
      ((frame t)⁻¹ : Sˣ).val * action t * (frame (t+1)).val).prod =
      ((frame start)⁻¹ : Sˣ).val *
        ((List.range' start count).map action).prod * (frame (start+count)).val := by
  induction count generalizing start with
  | zero => simp [List.range']
  | succ count ih =>
      simp only [List.range'_succ, List.map_cons, List.prod_cons]
      rw [ih]
      have cancel : (frame (start+1)).val * ((frame (start+1))⁻¹ : Sˣ).val = 1 := by
        rw [← Units.val_mul]
        simp
      rw [show start + 1 + count = start + (count + 1) by omega]
      simp only [mul_assoc, ← mul_assoc (frame (start+1)).val, cancel, one_mul]

end PvsNP.MovingGaugeFeedback

theorem solution {S : Type} [Monoid S]
    (frame : ℕ → Sˣ) (action : ℕ → S) (start count : ℕ) :
    ((List.range' start count).map fun t =>
      ((frame t)⁻¹ : Sˣ).val * action t * (frame (t+1)).val).prod =
      ((frame start)⁻¹ : Sˣ).val *
        ((List.range' start count).map action).prod * (frame (start+count)).val := by
  exact PvsNP.MovingGaugeFeedback.telescope frame action start count
