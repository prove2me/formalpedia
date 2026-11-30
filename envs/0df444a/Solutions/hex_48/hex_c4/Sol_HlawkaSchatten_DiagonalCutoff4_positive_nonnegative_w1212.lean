-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1212
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T16:07:16.883438+00:00
-- url     : https://prove2.me/submissions/e3ea7d78-37e7-4a42-a57f-81521b73a369

import Theorems.hex_73.hex_6e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1212_b0
import Theorems.hex_50.hex_b2.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1212_b1
import Theorems.hex_fc.hex_5c.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1212_b2
import Theorems.hex_48.hex_c9.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1212_b3
import Theorems.hex_4b.hex_8c.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1212
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem positive_nonnegative_w1212 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (2101/512 : ℝ) ≤ p) (hpb : p ≤ (8405/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (4713791/3125000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hlower : ∀ i h, i ≠ h → (0:ℝ)*pair X i i ≤ pair X i h := by simpa using hsign
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_block_w1212_b0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_block_w1212_b1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_block_w1212_b2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_block_w1212_b3 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h2 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h2 i h hih).1; nlinarith only [hh,hmain i])
  exact box_nonnegative_w1212 p hpa hpb X h3
end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (2101/512 : ℝ) ≤ p) (hpb : p ≤ (8405/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (4713791/3125000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1212 p A d hA hpa hpb X hX hsign hratio

#print axioms solution
