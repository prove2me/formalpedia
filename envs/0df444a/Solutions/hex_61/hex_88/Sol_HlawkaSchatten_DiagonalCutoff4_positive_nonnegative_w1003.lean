-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1003
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T12:02:36.929583+00:00
-- url     : https://prove2.me/submissions/b67679b5-2ffd-454c-bbb5-6251129cbf51

import Theorems.hex_fe.hex_09.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_s0
import Theorems.hex_06.hex_63.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_s1
import Theorems.hex_a1.hex_8d.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_s2
import Theorems.hex_8f.hex_04.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_s3
import Theorems.hex_49.hex_16.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_s4
import Theorems.hex_4d.hex_97.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_s5
import Theorems.hex_53.hex_5e.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_s6
import Theorems.hex_eb.hex_07.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_s7
import Theorems.hex_13.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_s8
import Theorems.hex_64.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_s9
import Theorems.hex_e9.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_s10
import Theorems.hex_00.hex_b5.Thm_HlawkaSchatten_DiagonalCutoff4_rectangle_w1003_box
import Theorems.hex_5a.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_box_nonnegative_w1003
set_option autoImplicit false
set_option maxHeartbeats 4000000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4

theorem positive_nonnegative_w1003 (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8195/2048 : ℝ) ≤ p) (hpb : p ≤ (2049/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (29353803/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  have hmain (i : Fin 3) : 0 ≤ pair X i i := (abs_nonneg _).trans (hX.maximal i i)
  have h0 := rectangle_w1003_s0 p A d hA hpa hpb X hX hsign
    hratio (by simpa using hsign)
  have h1 := rectangle_w1003_s1 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h0 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h0 i j hij).1; nlinarith only [hh,hmain i])
  have h2 := rectangle_w1003_s2 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h1 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h1 i j hij).1; nlinarith only [hh,hmain i])
  have h3 := rectangle_w1003_s3 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h2 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h2 i j hij).1; nlinarith only [hh,hmain i])
  have h4 := rectangle_w1003_s4 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h3 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h3 i j hij).1; nlinarith only [hh,hmain i])
  have h5 := rectangle_w1003_s5 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h4 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h4 i j hij).1; nlinarith only [hh,hmain i])
  have h6 := rectangle_w1003_s6 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h5 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h5 i j hij).1; nlinarith only [hh,hmain i])
  have h7 := rectangle_w1003_s7 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h6 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h6 i j hij).1; nlinarith only [hh,hmain i])
  have h8 := rectangle_w1003_s8 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h7 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h7 i j hij).1; nlinarith only [hh,hmain i])
  have h9 := rectangle_w1003_s9 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h8 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h8 i j hij).1; nlinarith only [hh,hmain i])
  have h10 := rectangle_w1003_s10 p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h9 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h9 i j hij).1; nlinarith only [hh,hmain i])
  have h11 := rectangle_w1003_box p A d hA hpa hpb X hX hsign
    (by intro i j hij; have hh := (h10 i j hij).2; nlinarith only [hh,hmain i])
    (by intro i j hij; have hh := (h10 i j hij).1; nlinarith only [hh,hmain i])
  exact box_nonnegative_w1003 p hpa hpb X h11

end HlawkaSchatten.DiagonalCutoff4

open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6 HlawkaSchatten.DiagonalCutoff4

theorem solution (p A d : ℝ) (hA : A ≤ 3)
    (hpa : (8195/2048 : ℝ) ≤ p) (hpb : p ≤ (2049/512 : ℝ))
    (X : Fin 3 → Fin 3 → ℝ) (hX : Frame p (29353803/20000000 : ℝ) A d X)
    (hsign : ∀ i h, i ≠ h → 0 ≤ pair X i h)
    (hratio : ∀ i h, i ≠ h → |pair X i h| ≤ (2/5 : ℝ)*pair X i i) :
    0 ≤ tripleDeficit p (cyclicConstant p) X := by
  exact HlawkaSchatten.DiagonalCutoff4.positive_nonnegative_w1003 p A d hA hpa hpb X hX hsign hratio

#print axioms solution
