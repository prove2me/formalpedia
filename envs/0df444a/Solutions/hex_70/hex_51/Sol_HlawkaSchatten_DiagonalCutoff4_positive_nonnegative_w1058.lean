-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1058
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:01:14.981333+00:00
-- url     : https://prove2.me/submissions/ce9d65a6-88fc-4942-a4e7-e3f7ff1c2e5f

import Theorems.hex_a8.hex_a2.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1058_b0
import Theorems.hex_82.hex_a5.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1058_b1
import Theorems.hex_94.hex_0e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1058_b2
import Theorems.hex_0d.hex_f4.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1058_b3
import Theorems.hex_60.hex_61.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1058
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem positive_nonnegative_w1058 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (4125/1024 : ℝ) ≤ p) (hpb : p ≤ (8251/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (29567487/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hlower : ∀ i h, i ≠ h → (0:ℝ)*pair X i i ≤ pair X i h := by simpa using hsign
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_block_w1058_b0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_block_w1058_b1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_block_w1058_b2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_block_w1058_b3 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h2 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h2 i h hih).1; nlinarith only [hh,hmain i])
  exact box_nonnegative_w1058 p hpa hpb X h3
end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (4125/1024 : ℝ) ≤ p) (hpb : p ≤ (8251/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (29567487/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1058 p A d hA hpa hpb X hX hsign hratio

#print axioms solution
