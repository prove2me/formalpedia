-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_extremized_pool
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T12:38:41.326937+00:00
-- url     : https://prove2.me/submissions/2e86342d-8215-40d7-9a81-dc6b816107eb

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u

namespace PriorAgnosticAgg

namespace ExtPool

set_option maxHeartbeats 4000000 in
lemma ExtQ1_box0 (x c : ℝ) (h1 : (0:ℝ) ≤ x) (h2 : x ≤ (1:ℝ)) (h3 : (0:ℝ) ≤ c) (h4 : c ≤ (3/5:ℝ)) :
    0 ≤ -4*c^3*x + 4*c^3 + 5*c^2*x^2 - 2*c^2*x + c^2 - 6*c*x^3 - 4*c*x^2 + 2*c*x + x^4 + 2*x^3 + x^2 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 45 * Y ^ (4:ℕ) * U ^ (2:ℕ) * V + 153 * Y ^ (4:ℕ) * U ^ (3:ℕ) + 150 * X * Y ^ (3:ℕ) * U * V ^ (2:ℕ) + 390 * X * Y ^ (3:ℕ) * U ^ (2:ℕ) * V + 564 * X * Y ^ (3:ℕ) * U ^ (3:ℕ) + 125 * X ^ (2:ℕ) * Y ^ (2:ℕ) * V ^ (3:ℕ) + 525 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U * V ^ (2:ℕ) + 900 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) * V + 824 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (3:ℕ) + 500 * X ^ (3:ℕ) * Y * V ^ (3:ℕ) + 900 * X ^ (3:ℕ) * Y * U * V ^ (2:ℕ) + 660 * X ^ (3:ℕ) * Y * U ^ (2:ℕ) * V + 368 * X ^ (3:ℕ) * Y * U ^ (3:ℕ) + 500 * X ^ (4:ℕ) * V ^ (3:ℕ) + 900 * X ^ (4:ℕ) * U * V ^ (2:ℕ) + 480 * X ^ (4:ℕ) * U ^ (2:ℕ) * V + 80 * X ^ (4:ℕ) * U ^ (3:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (x - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1:ℝ) - x))
    (by linarith : (0:ℝ) ≤ (c - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((3/5:ℝ) - c))
  have e : (27:ℝ) * (-4*c^3*x + 4*c^3 + 5*c^2*x^2 - 2*c^2*x + c^2 - 6*c*x^3 - 4*c*x^2 + 2*c*x + x^4 + 2*x^3 + x^2) = 45 * ((1:ℝ) - x) ^ (4:ℕ) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 153 * ((1:ℝ) - x) ^ (4:ℕ) * (c - (0:ℝ)) ^ (3:ℕ) + 150 * (x - (0:ℝ)) * ((1:ℝ) - x) ^ (3:ℕ) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 390 * (x - (0:ℝ)) * ((1:ℝ) - x) ^ (3:ℕ) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 564 * (x - (0:ℝ)) * ((1:ℝ) - x) ^ (3:ℕ) * (c - (0:ℝ)) ^ (3:ℕ) + 125 * (x - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * ((3/5:ℝ) - c) ^ (3:ℕ) + 525 * (x - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 900 * (x - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 824 * (x - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * (c - (0:ℝ)) ^ (3:ℕ) + 500 * (x - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) * ((3/5:ℝ) - c) ^ (3:ℕ) + 900 * (x - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 660 * (x - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 368 * (x - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) * (c - (0:ℝ)) ^ (3:ℕ) + 500 * (x - (0:ℝ)) ^ (4:ℕ) * ((3/5:ℝ) - c) ^ (3:ℕ) + 900 * (x - (0:ℝ)) ^ (4:ℕ) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 480 * (x - (0:ℝ)) ^ (4:ℕ) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 80 * (x - (0:ℝ)) ^ (4:ℕ) * (c - (0:ℝ)) ^ (3:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 27)).1 hk

set_option maxHeartbeats 4000000 in
lemma ExtQ1_all (x c : ℝ) (h1 : (0:ℝ) ≤ x) (h2 : x ≤ (1:ℝ)) (h3 : (0:ℝ) ≤ c) (h4 : c ≤ (3/5:ℝ)) :
    0 ≤ -4*c^3*x + 4*c^3 + 5*c^2*x^2 - 2*c^2*x + c^2 - 6*c*x^3 - 4*c*x^2 + 2*c*x + x^4 + 2*x^3 + x^2 := by
  exact ExtQ1_box0 x c (by linarith) (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
lemma ExtQ2_box0 (x c : ℝ) (h1 : (0:ℝ) ≤ x) (h2 : x ≤ (1/2:ℝ)) (h3 : (0:ℝ) ≤ c) (h4 : c ≤ (3/5:ℝ)) :
    0 ≤ 4*c^3*x^4 - 4*c^3*x^3 + c^2*x^4 - 2*c^2*x^3 + 5*c^2*x^2 + 2*c*x^3 - 4*c*x^2 - 6*c*x + x^2 + 2*x + 1 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 2000 * Y ^ (4:ℕ) * V ^ (3:ℕ) + 6000 * Y ^ (4:ℕ) * U * V ^ (2:ℕ) + 6000 * Y ^ (4:ℕ) * U ^ (2:ℕ) * V + 2000 * Y ^ (4:ℕ) * U ^ (3:ℕ) + 10000 * X * Y ^ (3:ℕ) * V ^ (3:ℕ) + 26400 * X * Y ^ (3:ℕ) * U * V ^ (2:ℕ) + 22800 * X * Y ^ (3:ℕ) * U ^ (2:ℕ) * V + 6400 * X * Y ^ (3:ℕ) * U ^ (3:ℕ) + 18500 * X ^ (2:ℕ) * Y ^ (2:ℕ) * V ^ (3:ℕ) + 43500 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U * V ^ (2:ℕ) + 32400 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) * V + 7400 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (3:ℕ) + 15000 * X ^ (3:ℕ) * Y * V ^ (3:ℕ) + 32100 * X ^ (3:ℕ) * Y * U * V ^ (2:ℕ) + 20820 * X ^ (3:ℕ) * Y * U ^ (2:ℕ) * V + 3504 * X ^ (3:ℕ) * Y * U ^ (3:ℕ) + 4500 * X ^ (4:ℕ) * V ^ (3:ℕ) + 9000 * X ^ (4:ℕ) * U * V ^ (2:ℕ) + 5265 * X ^ (4:ℕ) * U ^ (2:ℕ) * V + 657 * X ^ (4:ℕ) * U ^ (3:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (x - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1/2:ℝ) - x))
    (by linarith : (0:ℝ) ≤ (c - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((3/5:ℝ) - c))
  have e : (27:ℝ) * (4*c^3*x^4 - 4*c^3*x^3 + c^2*x^4 - 2*c^2*x^3 + 5*c^2*x^2 + 2*c*x^3 - 4*c*x^2 - 6*c*x + x^2 + 2*x + 1) = 2000 * ((1/2:ℝ) - x) ^ (4:ℕ) * ((3/5:ℝ) - c) ^ (3:ℕ) + 6000 * ((1/2:ℝ) - x) ^ (4:ℕ) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 6000 * ((1/2:ℝ) - x) ^ (4:ℕ) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 2000 * ((1/2:ℝ) - x) ^ (4:ℕ) * (c - (0:ℝ)) ^ (3:ℕ) + 10000 * (x - (0:ℝ)) * ((1/2:ℝ) - x) ^ (3:ℕ) * ((3/5:ℝ) - c) ^ (3:ℕ) + 26400 * (x - (0:ℝ)) * ((1/2:ℝ) - x) ^ (3:ℕ) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 22800 * (x - (0:ℝ)) * ((1/2:ℝ) - x) ^ (3:ℕ) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 6400 * (x - (0:ℝ)) * ((1/2:ℝ) - x) ^ (3:ℕ) * (c - (0:ℝ)) ^ (3:ℕ) + 18500 * (x - (0:ℝ)) ^ (2:ℕ) * ((1/2:ℝ) - x) ^ (2:ℕ) * ((3/5:ℝ) - c) ^ (3:ℕ) + 43500 * (x - (0:ℝ)) ^ (2:ℕ) * ((1/2:ℝ) - x) ^ (2:ℕ) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 32400 * (x - (0:ℝ)) ^ (2:ℕ) * ((1/2:ℝ) - x) ^ (2:ℕ) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 7400 * (x - (0:ℝ)) ^ (2:ℕ) * ((1/2:ℝ) - x) ^ (2:ℕ) * (c - (0:ℝ)) ^ (3:ℕ) + 15000 * (x - (0:ℝ)) ^ (3:ℕ) * ((1/2:ℝ) - x) * ((3/5:ℝ) - c) ^ (3:ℕ) + 32100 * (x - (0:ℝ)) ^ (3:ℕ) * ((1/2:ℝ) - x) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 20820 * (x - (0:ℝ)) ^ (3:ℕ) * ((1/2:ℝ) - x) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 3504 * (x - (0:ℝ)) ^ (3:ℕ) * ((1/2:ℝ) - x) * (c - (0:ℝ)) ^ (3:ℕ) + 4500 * (x - (0:ℝ)) ^ (4:ℕ) * ((3/5:ℝ) - c) ^ (3:ℕ) + 9000 * (x - (0:ℝ)) ^ (4:ℕ) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 5265 * (x - (0:ℝ)) ^ (4:ℕ) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 657 * (x - (0:ℝ)) ^ (4:ℕ) * (c - (0:ℝ)) ^ (3:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 27)).1 hk

set_option maxHeartbeats 4000000 in
lemma ExtQ2_box1 (x c : ℝ) (h1 : (1/2:ℝ) ≤ x) (h2 : x ≤ (1:ℝ)) (h3 : (0:ℝ) ≤ c) (h4 : c ≤ (3/5:ℝ)) :
    0 ≤ 4*c^3*x^4 - 4*c^3*x^3 + c^2*x^4 - 2*c^2*x^3 + 5*c^2*x^2 + 2*c*x^3 - 4*c*x^2 - 6*c*x + x^2 + 2*x + 1 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 4500 * Y ^ (4:ℕ) * V ^ (3:ℕ) + 9000 * Y ^ (4:ℕ) * U * V ^ (2:ℕ) + 5265 * Y ^ (4:ℕ) * U ^ (2:ℕ) * V + 657 * Y ^ (4:ℕ) * U ^ (3:ℕ) + 21000 * X * Y ^ (3:ℕ) * V ^ (3:ℕ) + 39900 * X * Y ^ (3:ℕ) * U * V ^ (2:ℕ) + 21300 * X * Y ^ (3:ℕ) * U ^ (2:ℕ) * V + 1752 * X * Y ^ (3:ℕ) * U ^ (3:ℕ) + 36500 * X ^ (2:ℕ) * Y ^ (2:ℕ) * V ^ (3:ℕ) + 66900 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U * V ^ (2:ℕ) + 33840 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) * V + 2144 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (3:ℕ) + 28000 * X ^ (3:ℕ) * Y * V ^ (3:ℕ) + 50400 * X ^ (3:ℕ) * Y * U * V ^ (2:ℕ) + 25440 * X ^ (3:ℕ) * Y * U ^ (2:ℕ) * V + 2176 * X ^ (3:ℕ) * Y * U ^ (3:ℕ) + 8000 * X ^ (4:ℕ) * V ^ (3:ℕ) + 14400 * X ^ (4:ℕ) * U * V ^ (2:ℕ) + 7680 * X ^ (4:ℕ) * U ^ (2:ℕ) * V + 1280 * X ^ (4:ℕ) * U ^ (3:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (x - (1/2:ℝ))) (by linarith : (0:ℝ) ≤ ((1:ℝ) - x))
    (by linarith : (0:ℝ) ≤ (c - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((3/5:ℝ) - c))
  have e : (27:ℝ) * (4*c^3*x^4 - 4*c^3*x^3 + c^2*x^4 - 2*c^2*x^3 + 5*c^2*x^2 + 2*c*x^3 - 4*c*x^2 - 6*c*x + x^2 + 2*x + 1) = 4500 * ((1:ℝ) - x) ^ (4:ℕ) * ((3/5:ℝ) - c) ^ (3:ℕ) + 9000 * ((1:ℝ) - x) ^ (4:ℕ) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 5265 * ((1:ℝ) - x) ^ (4:ℕ) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 657 * ((1:ℝ) - x) ^ (4:ℕ) * (c - (0:ℝ)) ^ (3:ℕ) + 21000 * (x - (1/2:ℝ)) * ((1:ℝ) - x) ^ (3:ℕ) * ((3/5:ℝ) - c) ^ (3:ℕ) + 39900 * (x - (1/2:ℝ)) * ((1:ℝ) - x) ^ (3:ℕ) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 21300 * (x - (1/2:ℝ)) * ((1:ℝ) - x) ^ (3:ℕ) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 1752 * (x - (1/2:ℝ)) * ((1:ℝ) - x) ^ (3:ℕ) * (c - (0:ℝ)) ^ (3:ℕ) + 36500 * (x - (1/2:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * ((3/5:ℝ) - c) ^ (3:ℕ) + 66900 * (x - (1/2:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 33840 * (x - (1/2:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 2144 * (x - (1/2:ℝ)) ^ (2:ℕ) * ((1:ℝ) - x) ^ (2:ℕ) * (c - (0:ℝ)) ^ (3:ℕ) + 28000 * (x - (1/2:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) * ((3/5:ℝ) - c) ^ (3:ℕ) + 50400 * (x - (1/2:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 25440 * (x - (1/2:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 2176 * (x - (1/2:ℝ)) ^ (3:ℕ) * ((1:ℝ) - x) * (c - (0:ℝ)) ^ (3:ℕ) + 8000 * (x - (1/2:ℝ)) ^ (4:ℕ) * ((3/5:ℝ) - c) ^ (3:ℕ) + 14400 * (x - (1/2:ℝ)) ^ (4:ℕ) * (c - (0:ℝ)) * ((3/5:ℝ) - c) ^ (2:ℕ) + 7680 * (x - (1/2:ℝ)) ^ (4:ℕ) * (c - (0:ℝ)) ^ (2:ℕ) * ((3/5:ℝ) - c) + 1280 * (x - (1/2:ℝ)) ^ (4:ℕ) * (c - (0:ℝ)) ^ (3:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 27)).1 hk

set_option maxHeartbeats 4000000 in
lemma ExtQ2_all (x c : ℝ) (h1 : (0:ℝ) ≤ x) (h2 : x ≤ (1:ℝ)) (h3 : (0:ℝ) ≤ c) (h4 : c ≤ (3/5:ℝ)) :
    0 ≤ 4*c^3*x^4 - 4*c^3*x^3 + c^2*x^4 - 2*c^2*x^3 + 5*c^2*x^2 + 2*c*x^3 - 4*c*x^2 - 6*c*x + x^2 + 2*x + 1 := by
  rcases le_total x (1/2:ℝ) with h1 | h1
  · exact ExtQ2_box0 x c (by linarith) (by linarith) (by linarith) (by linarith)
  · exact ExtQ2_box1 x c (by linarith) (by linarith) (by linarith) (by linarith)


lemma polyI (x c : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 3/5) :
    4*(1+x)^2*(c+(1-c)*x)^2 ≤ (c+(1-c)*x+x^2)^2*((1+x)^2+4*(1+c)*(1-x)) := by
  have hq := ExtQ1_all x c h0 h1 c0 c1
  have e : (c+(1-c)*x+x^2)^2*((1+x)^2+4*(1+c)*(1-x)) - 4*(1+x)^2*(c+(1-c)*x)^2 =
      (-4*c^3*x + 4*c^3 + 5*c^2*x^2 - 2*c^2*x + c^2 - 6*c*x^3 - 4*c*x^2 + 2*c*x + x^4 + 2*x^3 + x^2)
        * (1-x)^2 := by ring
  nlinarith [mul_nonneg hq (sq_nonneg (1-x))]

lemma polyII (x c : ℝ) (h0 : 0 ≤ x) (h1 : x ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 3/5) :
    4*(1+x)^2*(x*(c*x+1-c))^2 ≤ (1+x*(c*x+1-c))^2*((1+x)^2-4*(1+c)*x*(1-x)) := by
  have hq := ExtQ2_all x c h0 h1 c0 c1
  have e : (1+x*(c*x+1-c))^2*((1+x)^2-4*(1+c)*x*(1-x)) - 4*(1+x)^2*(x*(c*x+1-c))^2 =
      (4*c^3*x^4 - 4*c^3*x^3 + c^2*x^4 - 2*c^2*x^3 + 5*c^2*x^2 + 2*c*x^3 - 4*c*x^2 - 6*c*x + x^2 + 2*x + 1)
        * (1-x)^2 := by ring
  nlinarith [mul_nonneg hq (sq_nonneg (1-x))]

lemma coreI (x c r : ℝ) (hx0 : 0 < x) (hx1 : x ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 3/5) (hr0 : 0 ≤ r)
    (hr : x^2 ≤ r*(c+(1-c)*x)) :
    4*(1+x)^2 ≤ (1+r)^2*((1+x)^2+4*(1+c)*(1-x)) := by
  set L := c+(1-c)*x with hL
  have hLp : 0 < L := by rw [hL]; nlinarith
  set W := (1+x)^2+4*(1+c)*(1-x) with hW
  have hWp : 0 ≤ W := by rw [hW]; nlinarith
  have hD0 : 0 ≤ L + x^2 := by positivity
  have hD : L + x^2 ≤ (1+r)*L := by nlinarith
  have hD2 : (L + x^2)^2 ≤ ((1+r)*L)^2 := pow_le_pow_left₀ hD0 hD 2
  have hP := polyI x c hx0.le hx1 c0 c1
  rw [← hL, ← hW] at hP
  have h3 : 4*(1+x)^2 * L^2 ≤ ((1+r)^2*W) * L^2 := by
    calc 4*(1+x)^2 * L^2 = 4*(1+x)^2*L^2 := by ring
      _ ≤ (L+x^2)^2 * W := hP
      _ ≤ ((1+r)*L)^2 * W := mul_le_mul_of_nonneg_right hD2 hWp
      _ = ((1+r)^2*W) * L^2 := by ring
  exact le_of_mul_le_mul_right h3 (by positivity)

lemma coreII (x c r : ℝ) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (c0 : 0 ≤ c) (c1 : c ≤ 3/5) (hr0 : 0 ≤ r)
    (hr : r ≤ x*(c*x+1-c)) :
    4*(1+x)^2*r^2 ≤ (1+r)^2*((1+x)^2-4*(1+c)*x*(1-x)) := by
  set R := x*(c*x+1-c) with hR
  have hR0 : 0 ≤ R := by rw [hR]; apply mul_nonneg hx0; nlinarith
  have h1 : r*(1+R) ≤ R*(1+r) := by nlinarith
  have h2 : (r*(1+R))^2 ≤ (R*(1+r))^2 := pow_le_pow_left₀ (by positivity) h1 2
  have hP := polyII x c hx0 hx1 c0 c1
  rw [← hR] at hP
  have h3 : (4*(1+x)^2*r^2) * (1+R)^2 ≤ ((1+r)^2*((1+x)^2-4*(1+c)*x*(1-x))) * (1+R)^2 := by
    calc (4*(1+x)^2*r^2) * (1+R)^2 = 4*(1+x)^2 * (r*(1+R))^2 := by ring
      _ ≤ 4*(1+x)^2 * (R*(1+r))^2 := mul_le_mul_of_nonneg_left h2 (by positivity)
      _ = (4*(1+x)^2*R^2) * (1+r)^2 := by ring
      _ ≤ ((1+R)^2*((1+x)^2-4*(1+c)*x*(1-x))) * (1+r)^2 :=
          mul_le_mul_of_nonneg_right hP (by positivity)
      _ = ((1+r)^2*((1+x)^2-4*(1+c)*x*(1-x))) * (1+R)^2 := by ring
  exact le_of_mul_le_mul_right h3 (by positivity)

lemma young_upper (x c : ℝ) (hx : 0 < x) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    x ^ (1 + c) ≤ x*(c*x+1-c) := by
  rw [Real.rpow_add hx, Real.rpow_one]
  have h := Real.geom_mean_le_arith_mean2_weighted c0 (by linarith : (0:ℝ) ≤ 1 - c) hx.le
    zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h
  have := mul_le_mul_of_nonneg_left h hx.le
  linarith

lemma young_lower (x c : ℝ) (hx : 0 < x) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    x ^ 2 ≤ x ^ (1 + c) * (c + (1 - c) * x) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (by linarith : (0:ℝ) ≤ 1 - c) c0 hx.le
    zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h
  have e : x ^ 2 = x ^ (1 + c) * x ^ (1 - c) := by
    rw [← Real.rpow_add hx, show (1 + c) + (1 - c) = (2:ℝ) by ring, Real.rpow_two]
  rw [e]
  apply mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx.le _)

/-- The extremized linear pool `t_k(A) = A^k / (A^k + (1-A)^k)`. -/
noncomputable def T (k A : ℝ) : ℝ := A ^ k / (A ^ k + (1 - A) ^ k)

lemma den_pos {k A : ℝ} (hk : 0 < k) (hA : A ∈ Set.Icc (0:ℝ) 1) : 0 < A ^ k + (1 - A) ^ k := by
  rcases eq_or_lt_of_le hA.1 with h | h
  · rw [← h, Real.zero_rpow hk.ne', sub_zero, Real.one_rpow]; norm_num
  · have := Real.rpow_pos_of_pos h k
    have := Real.rpow_nonneg (by linarith [hA.2] : (0:ℝ) ≤ 1 - A) k
    linarith

lemma T_mem {k A : ℝ} (hk : 0 < k) (hA : A ∈ Set.Icc (0:ℝ) 1) : T k A ∈ Set.Icc (0:ℝ) 1 := by
  have hd := den_pos hk hA
  have h1 := Real.rpow_nonneg hA.1 k
  have h2 := Real.rpow_nonneg (by linarith [hA.2] : (0:ℝ) ≤ 1 - A) k
  unfold T
  exact ⟨div_nonneg h1 hd.le, (div_le_one hd).2 (by linarith)⟩

lemma T_compl {k A : ℝ} (hk : 0 < k) (hA : A ∈ Set.Icc (0:ℝ) 1) : T k (1 - A) = 1 - T k A := by
  have hd := den_pos hk hA
  unfold T
  rw [show 1 - (1 - A) = A by ring, eq_sub_iff_add_eq, add_comm ((1 - A) ^ k) (A ^ k), ← add_div,
    add_comm ((1 - A) ^ k) (A ^ k), div_self hd.ne']

lemma T_half {k : ℝ} (hk : 0 < k) : T k (1/2) = 1/2 := by
  unfold T
  have : (0:ℝ) < (1/2:ℝ) ^ k := by positivity
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num]
  field_simp
  ring

/-- Case `A ≥ 1/2`: the forecast side. -/
lemma keyHi1 {k A : ℝ} (hk1 : 1 ≤ k) (hk2 : k ≤ 8/5) (hA1 : 1/2 ≤ A) (hA2 : A ≤ 1) :
    T k A ^ 2 ≤ 1/4 + k*(A - 1/2) + 2*k*(A - 1/2)^2 := by
  have hk : 0 < k := by linarith
  rcases eq_or_lt_of_le hA2 with h | h
  · rw [h]; unfold T
    rw [sub_self, Real.zero_rpow hk.ne', Real.one_rpow]; norm_num; nlinarith
  · have hA0 : 0 < A := by linarith
    set x := (1 - A) / A with hx
    have hx0 : 0 < x := div_pos (by linarith) hA0
    have hx1 : x ≤ 1 := by rw [hx, div_le_one hA0]; linarith
    have hxA : 1 - A = x * A := by rw [hx]; field_simp
    have hAx : A = 1 / (1 + x) := by field_simp; linarith
    set r := x ^ k with hr
    have hr0 : 0 ≤ r := Real.rpow_nonneg hx0.le k
    have hu : 0 < A ^ k := Real.rpow_pos_of_pos hA0 k
    have hT : T k A = 1 / (1 + r) := by
      unfold T
      rw [hxA, Real.mul_rpow hx0.le hA0.le, ← hr]
      field_simp
    have hlow : x ^ 2 ≤ r * ((k-1) + (1-(k-1))*x) := by
      have := young_lower x (k-1) hx0 (by linarith) (by linarith)
      rw [show 1 + (k - 1) = k by ring] at this
      exact this
    have hc := coreI x (k-1) r hx0 hx1 (by linarith) (by linarith) hr0 hlow
    have eR : 1/4 + k*(A - 1/2) + 2*k*(A - 1/2)^2 = ((1+x)^2+4*(1+(k-1))*(1-x)) / (4*(1+x)^2) := by
      rw [hAx]; field_simp; ring
    rw [hT, eR, div_pow, one_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- Case `A ≥ 1/2`: the complementary side. -/
lemma keyHi2 {k A : ℝ} (hk1 : 1 ≤ k) (hk2 : k ≤ 8/5) (hA1 : 1/2 ≤ A) (hA2 : A ≤ 1) :
    (1 - T k A) ^ 2 ≤ 1/4 - k*(A - 1/2) + 2*k*(A - 1/2)^2 := by
  have hk : 0 < k := by linarith
  rcases eq_or_lt_of_le hA2 with h | h
  · rw [h]; unfold T
    rw [sub_self, Real.zero_rpow hk.ne', Real.one_rpow]; norm_num; nlinarith
  · have hA0 : 0 < A := by linarith
    set x := (1 - A) / A with hx
    have hx0 : 0 < x := div_pos (by linarith) hA0
    have hx1 : x ≤ 1 := by rw [hx, div_le_one hA0]; linarith
    have hxA : 1 - A = x * A := by rw [hx]; field_simp
    have hAx : A = 1 / (1 + x) := by field_simp; linarith
    set r := x ^ k with hr
    have hr0 : 0 ≤ r := Real.rpow_nonneg hx0.le k
    have hu : 0 < A ^ k := Real.rpow_pos_of_pos hA0 k
    have hT : 1 - T k A = r / (1 + r) := by
      unfold T
      rw [hxA, Real.mul_rpow hx0.le hA0.le, ← hr]
      field_simp
      ring
    have hup : r ≤ x * ((k-1)*x + 1 - (k-1)) := by
      have := young_upper x (k-1) hx0 (by linarith) (by linarith)
      rw [show 1 + (k - 1) = k by ring] at this
      exact this
    have hc := coreII x (k-1) r hx0.le hx1 (by linarith) (by linarith) hr0 hup
    have eR : 1/4 - k*(A - 1/2) + 2*k*(A - 1/2)^2 =
        ((1+x)^2-4*(1+(k-1))*x*(1-x)) / (4*(1+x)^2) := by
      rw [hAx]; field_simp; ring
    rw [hT, eR, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith

/-- The one-dimensional certificate inequality, for all `A ∈ [0,1]`. -/
lemma key {k A : ℝ} (hk1 : 1 ≤ k) (hk2 : k ≤ 8/5) (hA : A ∈ Set.Icc (0:ℝ) 1) :
    T k A ^ 2 ≤ 1/4 + k*(A - 1/2) + 2*k*(A - 1/2)^2 := by
  rcases le_total (1/2) A with h | h
  · exact keyHi1 hk1 hk2 h hA.2
  · have hB : 1 - A ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hA.2], by linarith [hA.1]⟩
    have k2 := keyHi2 hk1 hk2 (by linarith : 1/2 ≤ 1 - A) (by linarith [hA.1])
    rw [T_compl (by linarith) hA] at k2
    have e : 1 - (1 - T k A) = T k A := by ring
    rw [e] at k2
    nlinarith

lemma key' {k A : ℝ} (hk1 : 1 ≤ k) (hk2 : k ≤ 8/5) (hA : A ∈ Set.Icc (0:ℝ) 1) :
    (1 - T k A) ^ 2 ≤ 1/4 - k*(A - 1/2) + 2*k*(A - 1/2)^2 := by
  have hB : 1 - A ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hA.2], by linarith [hA.1]⟩
  have h := key hk1 hk2 hB
  rw [T_compl (by linarith) hA] at h
  nlinarith

noncomputable def phiE (k x : ℝ) : ℝ := -k * (x - 1/2)

lemma minimax_of_eq (k : ℝ) (hk1 : 1 ≤ k) (hk2 : k ≤ 8/5) (f : ℝ → ℝ → ℝ)
    (hf : ∀ a b, f a b = T k ((a + b) / 2)) :
    RegGen.{u} f = ((1 / 4 : ℝ) : EReal) := by
  have hk : 0 < k := by linarith
  have hmid : ∀ a ∈ Set.Icc (0:ℝ) 1, ∀ b ∈ Set.Icc (0:ℝ) 1, (a + b) / 2 ∈ Set.Icc (0:ℝ) 1 := by
    intro a ha b hb
    exact ⟨by linarith [ha.1, hb.1], by linarith [ha.2, hb.2]⟩
  have hagg : IsAggFn f := by
    intro a ha b hb
    rw [hf]
    exact T_mem hk (hmid a ha b hb)
  have hfe : Function.uncurry f = fun p : ℝ × ℝ => T k ((p.1 + p.2) / 2) := by
    funext p; exact hf p.1 p.2
  have hfm : Measurable (Function.uncurry f) := by
    rw [hfe]; unfold T; fun_prop
  refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f (phiE k) k hagg hfm
    (by unfold phiE; fun_prop) ?_ ?_) ?_
  · intro x hx
    unfold phiE
    rw [abs_le]
    constructor <;> nlinarith [hx.1, hx.2]
  · intro a ha b hb
    have hm := hmid a ha b hb
    rw [hf]
    constructor
    · have h := key hk1 hk2 hm
      have e : (1 / 4 - phiE k a * a - phiE k b * b) -
          (1/4 + k*((a + b) / 2 - 1/2) + 2*k*((a + b) / 2 - 1/2)^2) = k * (a - b)^2 / 2 := by
        unfold phiE; ring
      nlinarith [mul_nonneg hk.le (sq_nonneg (a - b))]
    · have h := key' hk1 hk2 hm
      have e : (1 / 4 + phiE k a * (1 - a) + phiE k b * (1 - b)) -
          (1/4 - k*((a + b) / 2 - 1/2) + 2*k*((a + b) / 2 - 1/2)^2) = k * (a - b)^2 / 2 := by
        unfold phiE; ring
      nlinarith [mul_nonneg hk.le (sq_nonneg (a - b))]
  · have e : f (1 / 2) (1 / 2) = 1 / 2 := by
      rw [hf, show ((1:ℝ) / 2 + 1 / 2) / 2 = 1 / 2 by norm_num]
      exact T_half hk
    have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
    rw [e]; norm_num

lemma T_three_fifths {k : ℝ} (hk : 3 ≤ k) : 27/35 ≤ T k (3/5) := by
  unfold T
  rw [show (1:ℝ) - 3/5 = (2/3) * (3/5) by norm_num, Real.mul_rpow (by norm_num) (by norm_num)]
  have hu : (0:ℝ) < (3/5:ℝ) ^ k := by positivity
  have hs0 : (0:ℝ) ≤ (2/3:ℝ) ^ k := by positivity
  have hs : (2/3:ℝ) ^ k ≤ 8/27 := by
    have := Real.rpow_le_rpow_of_exponent_ge (by norm_num : (0:ℝ) < 2/3) (by norm_num) hk
    rw [show (3:ℝ) = ((3:ℕ):ℝ) by norm_num, Real.rpow_natCast] at this
    norm_num at this
    linarith
  rw [le_div_iff₀ (by positivity)]
  nlinarith

lemma fails_of_eq (k : ℝ) (hk : 3 ≤ k) (f : ℝ → ℝ → ℝ)
    (hf : ∀ a b, f a b = T k ((a + b) / 2)) :
    ((1 / 4 : ℝ) : EReal) < RegGen.{u} f := by
  have e : f (3 / 5) (3 / 5) = T k (3 / 5) := by
    rw [hf, show ((3:ℝ) / 5 + 3 / 5) / 2 = 3 / 5 by norm_num]
  have hT := T_three_fifths hk
  have h := (RegGen_ge_diag.{u} f (3 / 5) ⟨by norm_num, by norm_num⟩).2
  refine lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 ?_) h
  rw [e]
  nlinarith

end ExtPool

/-- **Extremized linear pools.** The aggregator
`f(x₁,x₂) = A^k / (A^k + (1-A)^k)` with `A = (x₁+x₂)/2` is general-minimax for every
exponent `k ∈ [1, 8/5]`, and is not minimax for any `k ≥ 3`. -/
theorem RegGen_extremized_pool_aux :
    (∀ k : ℝ, 1 ≤ k → k ≤ 8/5 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ k : ℝ, 3 ≤ k →
      ((1 / 4 : ℝ) : EReal) <
        RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))) :=
  ⟨fun k hk1 hk2 => ExtPool.minimax_of_eq k hk1 hk2 _ (fun _ _ => rfl),
   fun k hk => ExtPool.fails_of_eq k hk _ (fun _ _ => rfl)⟩

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    (∀ k : ℝ, 1 ≤ k → k ≤ 8/5 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal)) ∧
    (∀ k : ℝ, 3 ≤ k →
      ((1 / 4 : ℝ) : EReal) <
        RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))) :=
  RegGen_extremized_pool_aux.{u}
