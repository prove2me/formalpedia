-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1009
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:58:42.43778+00:00
-- url     : https://prove2.me/submissions/a5d14e74-37e5-489a-bef2-66acde4ab6fd

import Theorems.hex_8c.hex_6f.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1009_s0
import Theorems.hex_45.hex_83.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1009_s1
import Theorems.hex_0e.hex_15.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1009_s2
import Theorems.hex_ec.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1009_s3
import Theorems.hex_c2.hex_9d.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1009_s4
import Theorems.hex_e4.hex_5e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1009_s5
import Theorems.hex_e1.hex_ed.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1009_s6
import Theorems.hex_ee.hex_59.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1009_s7
import Theorems.hex_dd.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1009_s8
import Theorems.hex_cb.hex_95.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1009_s9
import Theorems.hex_a0.hex_46.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1009_box
import Theorems.hex_b7.hex_02.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1009
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

theorem positive_nonnegative_w1009 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8201/2048 : ℝ) ≤ p) (hpb : p ≤ (4101/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73442727/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1009_s0 p A d hA hpa hpb X hX hsign
    hratio (by simpa using hsign)
  have h1 := rectangle_w1009_s1 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h0 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h0 i j hij).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1009_s2 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h1 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h1 i j hij).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_w1009_s3 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h2 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h2 i j hij).1; nlinarith only [hh,hmain i])
  have h4 := rectangle_w1009_s4 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h3 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h3 i j hij).1; nlinarith only [hh,hmain i])
  have h5 := rectangle_w1009_s5 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h4 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h4 i j hij).1; nlinarith only [hh,hmain i])
  have h6 := rectangle_w1009_s6 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h5 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h5 i j hij).1; nlinarith only [hh,hmain i])
  have h7 := rectangle_w1009_s7 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h6 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h6 i j hij).1; nlinarith only [hh,hmain i])
  have h8 := rectangle_w1009_s8 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h7 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h7 i j hij).1; nlinarith only [hh,hmain i])
  have h9 := rectangle_w1009_s9 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h8 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h8 i j hij).1; nlinarith only [hh,hmain i])
  have h10 := rectangle_w1009_box p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h9 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h9 i j hij).1; nlinarith only [hh,hmain i])
  exact box_nonnegative_w1009 p hpa hpb X h10

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8201/2048 : ℝ) ≤ p) (hpb : p ≤ (4101/1024 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (73442727/50000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1009 p A d hA hpa hpb X hX hsign hratio

#print axioms solution
