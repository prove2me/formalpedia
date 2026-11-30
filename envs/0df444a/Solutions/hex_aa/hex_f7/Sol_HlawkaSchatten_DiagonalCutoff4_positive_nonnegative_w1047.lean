-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1047
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T13:52:58.605833+00:00
-- url     : https://prove2.me/submissions/a2326981-5d25-4330-889e-4f8262040d02

import Theorems.hex_32.hex_eb.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1047_b0
import Theorems.hex_15.hex_b4.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1047_b1
import Theorems.hex_da.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1047_b2
import Theorems.hex_c0.hex_ed.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1047_b3
import Theorems.hex_f5.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1047
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem positive_nonnegative_w1047 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8239/2048 : ℝ) ≤ p) (hpb : p ≤ (515/128 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73811781/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hlower : ∀ i h, i ≠ h → (0:ℝ)*pair X i i ≤ pair X i h := by simpa using hsign
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_block_w1047_b0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_block_w1047_b1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_block_w1047_b2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_block_w1047_b3 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h2 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h2 i h hih).1; nlinarith only [hh,hmain i])
  exact box_nonnegative_w1047 p hpa hpb X h3
end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8239/2048 : ℝ) ≤ p) (hpb : p ≤ (515/128 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73811781/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1047 p A d hA hpa hpb X hX hsign hratio

#print axioms solution
