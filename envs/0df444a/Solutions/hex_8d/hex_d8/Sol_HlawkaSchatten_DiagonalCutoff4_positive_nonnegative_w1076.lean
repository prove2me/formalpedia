-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1076
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T14:14:22.127184+00:00
-- url     : https://prove2.me/submissions/1d077a61-551b-4b4c-aa11-e9a5cd4fe9ab

import Theorems.hex_1b.hex_68.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1076_b0
import Theorems.hex_ad.hex_6f.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1076_b1
import Theorems.hex_7b.hex_f6.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1076_b2
import Theorems.hex_0a.hex_f1.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_block_w1076_b3
import Theorems.hex_52.hex_e9.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1076
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem positive_nonnegative_w1076 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148187611/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hlower : ∀ i h, i ≠ h → (0:ℝ)*pair X i i ≤ pair X i h := by simpa using hsign
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_block_w1076_b0 p A d hA hpa hpb X hX hsign hratio hlower
  have h1 := rectangle_block_w1076_b1 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h0 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h0 i h hih).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_block_w1076_b2 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h1 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h1 i h hih).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_block_w1076_b3 p A d hA hpa hpb X hX hsign
    (by intro i h hih; have hh := (h2 i h hih).2; nlinarith only [hh,hmain i])
    (by intro i h hih; have hh := (h2 i h hih).1; nlinarith only [hh,hmain i])
  exact box_nonnegative_w1076 p hpa hpb X h3
end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (2067/512 : ℝ) ≤ p) (hpb : p ≤ (8269/2048 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (148187611/100000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1076 p A d hA hpa hpb X hX hsign hratio

#print axioms solution
