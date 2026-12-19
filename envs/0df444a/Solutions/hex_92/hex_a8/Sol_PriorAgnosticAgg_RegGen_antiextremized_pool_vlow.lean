-- Prove2me | solution 1 for PriorAgnosticAgg.RegGen_antiextremized_pool_vlow
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T13:11:28.222037+00:00
-- url     : https://prove2.me/submissions/dffe8720-15a6-4382-9a61-2e3b51028ca4

import Mathlib
import Definitions.hex_41.hex_36.Def_PriorAgnosticAgg_InfoClasses
import Theorems.hex_71.hex_d4.Thm_PriorAgnosticAgg_RegGen_multiplier_certificate
import Theorems.hex_ef.hex_60.Thm_PriorAgnosticAgg_RegGen_ge_diag

universe u

namespace PriorAgnosticAgg

namespace ExtVLow

set_option maxHeartbeats 4000000 in
lemma EVloI_box0 (z k : ℝ) (h1 : (0:ℝ) ≤ z) (h2 : z ≤ (1:ℝ)) (h3 : (1/5:ℝ) ≤ k) (h4 : k ≤ (2/5:ℝ)) :
    0 ≤ -4*k^3*z^10 - 12*k^3*z^8 - 8*k^3*z^6 + 8*k^3*z^4 + 12*k^3*z^2 + 4*k^3 - 3*k^2*z^12 - 49*k^2*z^10/4 + 8*k^2*z^9 - 7*k^2*z^8/4 + 32*k^2*z^7 - 69*k^2*z^6/2 + 48*k^2*z^5 + 19*k^2*z^4/2 + 32*k^2*z^3 - 85*k^2*z^2/4 + 8*k^2*z - 3*k^2/4 + 2*k*z^12 + 2*k*z^11 + 29*k*z^10/2 + 21*k*z^9/2 + 2*k*z^8 - 14*k*z^7 + 47*k*z^6 + 23*k*z^5 - 8*k*z^4 - 24*k*z^3 + 13*k*z^2/2 + 5*k*z/2 - 9*z^10/4 - 9*z^9/2 + 9*z^8/2 + 27*z^7/2 - 27*z^5/2 - 9*z^4/2 + 9*z^3/2 + 9*z^2/4 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 1 * Y ^ (12:ℕ) * V ^ (3:ℕ) + 21 * Y ^ (12:ℕ) * U * V ^ (2:ℕ) + 72 * Y ^ (12:ℕ) * U ^ (2:ℕ) * V + 68 * Y ^ (12:ℕ) * U ^ (3:ℕ) + 422 * X * Y ^ (11:ℕ) * V ^ (3:ℕ) + 2052 * X * Y ^ (11:ℕ) * U * V ^ (2:ℕ) + 3394 * X * Y ^ (11:ℕ) * U ^ (2:ℕ) * V + 1956 * X * Y ^ (11:ℕ) * U ^ (3:ℕ) + 5974 * X ^ (2:ℕ) * Y ^ (10:ℕ) * V ^ (3:ℕ) + 25324 * X ^ (2:ℕ) * Y ^ (10:ℕ) * U * V ^ (2:ℕ) + 36383 * X ^ (2:ℕ) * Y ^ (10:ℕ) * U ^ (2:ℕ) * V + 18137 * X ^ (2:ℕ) * Y ^ (10:ℕ) * U ^ (3:ℕ) + 37240 * X ^ (3:ℕ) * Y ^ (9:ℕ) * V ^ (3:ℕ) + 145350 * X ^ (3:ℕ) * Y ^ (9:ℕ) * U * V ^ (2:ℕ) + 192870 * X ^ (3:ℕ) * Y ^ (9:ℕ) * U ^ (2:ℕ) * V + 88760 * X ^ (3:ℕ) * Y ^ (9:ℕ) * U ^ (3:ℕ) + 132637 * X ^ (4:ℕ) * Y ^ (8:ℕ) * V ^ (3:ℕ) + 487947 * X ^ (4:ℕ) * Y ^ (8:ℕ) * U * V ^ (2:ℕ) + 614119 * X ^ (4:ℕ) * Y ^ (8:ℕ) * U ^ (2:ℕ) * V + 268921 * X ^ (4:ℕ) * Y ^ (8:ℕ) * U ^ (3:ℕ) + 295378 * X ^ (5:ℕ) * Y ^ (7:ℕ) * V ^ (3:ℕ) + 1043078 * X ^ (5:ℕ) * Y ^ (7:ℕ) * U * V ^ (2:ℕ) + 1271526 * X ^ (5:ℕ) * Y ^ (7:ℕ) * U ^ (2:ℕ) * V + 542514 * X ^ (5:ℕ) * Y ^ (7:ℕ) * U ^ (3:ℕ) + 425448 * X ^ (6:ℕ) * Y ^ (6:ℕ) * V ^ (3:ℕ) + 1474168 * X ^ (6:ℕ) * Y ^ (6:ℕ) * U * V ^ (2:ℕ) + 1785096 * X ^ (6:ℕ) * Y ^ (6:ℕ) * U ^ (2:ℕ) * V + 762104 * X ^ (6:ℕ) * Y ^ (6:ℕ) * U ^ (3:ℕ) + 402448 * X ^ (7:ℕ) * Y ^ (5:ℕ) * V ^ (3:ℕ) + 1419408 * X ^ (7:ℕ) * Y ^ (5:ℕ) * U * V ^ (2:ℕ) + 1773456 * X ^ (7:ℕ) * Y ^ (5:ℕ) * U ^ (2:ℕ) * V + 782864 * X ^ (7:ℕ) * Y ^ (5:ℕ) * U ^ (3:ℕ) + 262992 * X ^ (8:ℕ) * Y ^ (4:ℕ) * V ^ (3:ℕ) + 1005872 * X ^ (8:ℕ) * Y ^ (4:ℕ) * U * V ^ (2:ℕ) + 1358384 * X ^ (8:ℕ) * Y ^ (4:ℕ) * U ^ (2:ℕ) * V + 635216 * X ^ (8:ℕ) * Y ^ (4:ℕ) * U ^ (3:ℕ) + 144160 * X ^ (9:ℕ) * Y ^ (3:ℕ) * V ^ (3:ℕ) + 623840 * X ^ (9:ℕ) * Y ^ (3:ℕ) * U * V ^ (2:ℕ) + 908640 * X ^ (9:ℕ) * Y ^ (3:ℕ) * U ^ (2:ℕ) * V + 439200 * X ^ (9:ℕ) * Y ^ (3:ℕ) * U ^ (3:ℕ) + 81408 * X ^ (10:ℕ) * Y ^ (2:ℕ) * V ^ (3:ℕ) + 365568 * X ^ (10:ℕ) * Y ^ (2:ℕ) * U * V ^ (2:ℕ) + 530176 * X ^ (10:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) * V + 249344 * X ^ (10:ℕ) * Y ^ (2:ℕ) * U ^ (3:ℕ) + 36352 * X ^ (11:ℕ) * Y * V ^ (3:ℕ) + 156672 * X ^ (11:ℕ) * Y * U * V ^ (2:ℕ) + 216064 * X ^ (11:ℕ) * Y * U ^ (2:ℕ) * V + 96256 * X ^ (11:ℕ) * Y * U ^ (3:ℕ) + 7680 * X ^ (12:ℕ) * V ^ (3:ℕ) + 32000 * X ^ (12:ℕ) * U * V ^ (2:ℕ) + 42240 * X ^ (12:ℕ) * U ^ (2:ℕ) * V + 17920 * X ^ (12:ℕ) * U ^ (3:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (z - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1:ℝ) - z))
    (by linarith : (0:ℝ) ≤ (k - (1/5:ℝ))) (by linarith : (0:ℝ) ≤ ((2/5:ℝ) - k))
  have e : (4:ℝ) * (-4*k^3*z^10 - 12*k^3*z^8 - 8*k^3*z^6 + 8*k^3*z^4 + 12*k^3*z^2 + 4*k^3 - 3*k^2*z^12 - 49*k^2*z^10/4 + 8*k^2*z^9 - 7*k^2*z^8/4 + 32*k^2*z^7 - 69*k^2*z^6/2 + 48*k^2*z^5 + 19*k^2*z^4/2 + 32*k^2*z^3 - 85*k^2*z^2/4 + 8*k^2*z - 3*k^2/4 + 2*k*z^12 + 2*k*z^11 + 29*k*z^10/2 + 21*k*z^9/2 + 2*k*z^8 - 14*k*z^7 + 47*k*z^6 + 23*k*z^5 - 8*k*z^4 - 24*k*z^3 + 13*k*z^2/2 + 5*k*z/2 - 9*z^10/4 - 9*z^9/2 + 9*z^8/2 + 27*z^7/2 - 27*z^5/2 - 9*z^4/2 + 9*z^3/2 + 9*z^2/4) = 1 * ((1:ℝ) - z) ^ (12:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 21 * ((1:ℝ) - z) ^ (12:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 72 * ((1:ℝ) - z) ^ (12:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 68 * ((1:ℝ) - z) ^ (12:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 422 * (z - (0:ℝ)) * ((1:ℝ) - z) ^ (11:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 2052 * (z - (0:ℝ)) * ((1:ℝ) - z) ^ (11:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 3394 * (z - (0:ℝ)) * ((1:ℝ) - z) ^ (11:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 1956 * (z - (0:ℝ)) * ((1:ℝ) - z) ^ (11:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 5974 * (z - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - z) ^ (10:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 25324 * (z - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - z) ^ (10:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 36383 * (z - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - z) ^ (10:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 18137 * (z - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - z) ^ (10:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 37240 * (z - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - z) ^ (9:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 145350 * (z - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - z) ^ (9:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 192870 * (z - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - z) ^ (9:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 88760 * (z - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - z) ^ (9:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 132637 * (z - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - z) ^ (8:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 487947 * (z - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - z) ^ (8:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 614119 * (z - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - z) ^ (8:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 268921 * (z - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - z) ^ (8:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 295378 * (z - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - z) ^ (7:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 1043078 * (z - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - z) ^ (7:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 1271526 * (z - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - z) ^ (7:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 542514 * (z - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - z) ^ (7:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 425448 * (z - (0:ℝ)) ^ (6:ℕ) * ((1:ℝ) - z) ^ (6:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 1474168 * (z - (0:ℝ)) ^ (6:ℕ) * ((1:ℝ) - z) ^ (6:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 1785096 * (z - (0:ℝ)) ^ (6:ℕ) * ((1:ℝ) - z) ^ (6:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 762104 * (z - (0:ℝ)) ^ (6:ℕ) * ((1:ℝ) - z) ^ (6:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 402448 * (z - (0:ℝ)) ^ (7:ℕ) * ((1:ℝ) - z) ^ (5:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 1419408 * (z - (0:ℝ)) ^ (7:ℕ) * ((1:ℝ) - z) ^ (5:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 1773456 * (z - (0:ℝ)) ^ (7:ℕ) * ((1:ℝ) - z) ^ (5:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 782864 * (z - (0:ℝ)) ^ (7:ℕ) * ((1:ℝ) - z) ^ (5:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 262992 * (z - (0:ℝ)) ^ (8:ℕ) * ((1:ℝ) - z) ^ (4:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 1005872 * (z - (0:ℝ)) ^ (8:ℕ) * ((1:ℝ) - z) ^ (4:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 1358384 * (z - (0:ℝ)) ^ (8:ℕ) * ((1:ℝ) - z) ^ (4:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 635216 * (z - (0:ℝ)) ^ (8:ℕ) * ((1:ℝ) - z) ^ (4:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 144160 * (z - (0:ℝ)) ^ (9:ℕ) * ((1:ℝ) - z) ^ (3:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 623840 * (z - (0:ℝ)) ^ (9:ℕ) * ((1:ℝ) - z) ^ (3:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 908640 * (z - (0:ℝ)) ^ (9:ℕ) * ((1:ℝ) - z) ^ (3:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 439200 * (z - (0:ℝ)) ^ (9:ℕ) * ((1:ℝ) - z) ^ (3:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 81408 * (z - (0:ℝ)) ^ (10:ℕ) * ((1:ℝ) - z) ^ (2:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 365568 * (z - (0:ℝ)) ^ (10:ℕ) * ((1:ℝ) - z) ^ (2:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 530176 * (z - (0:ℝ)) ^ (10:ℕ) * ((1:ℝ) - z) ^ (2:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 249344 * (z - (0:ℝ)) ^ (10:ℕ) * ((1:ℝ) - z) ^ (2:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 36352 * (z - (0:ℝ)) ^ (11:ℕ) * ((1:ℝ) - z) * ((2/5:ℝ) - k) ^ (3:ℕ) + 156672 * (z - (0:ℝ)) ^ (11:ℕ) * ((1:ℝ) - z) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 216064 * (z - (0:ℝ)) ^ (11:ℕ) * ((1:ℝ) - z) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 96256 * (z - (0:ℝ)) ^ (11:ℕ) * ((1:ℝ) - z) * (k - (1/5:ℝ)) ^ (3:ℕ) + 7680 * (z - (0:ℝ)) ^ (12:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 32000 * (z - (0:ℝ)) ^ (12:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 42240 * (z - (0:ℝ)) ^ (12:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 17920 * (z - (0:ℝ)) ^ (12:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 4)).1 hk

set_option maxHeartbeats 4000000 in
lemma EVloI_all (z k : ℝ) (h1 : (0:ℝ) ≤ z) (h2 : z ≤ (1:ℝ)) (h3 : (1/5:ℝ) ≤ k) (h4 : k ≤ (2/5:ℝ)) :
    0 ≤ -4*k^3*z^10 - 12*k^3*z^8 - 8*k^3*z^6 + 8*k^3*z^4 + 12*k^3*z^2 + 4*k^3 - 3*k^2*z^12 - 49*k^2*z^10/4 + 8*k^2*z^9 - 7*k^2*z^8/4 + 32*k^2*z^7 - 69*k^2*z^6/2 + 48*k^2*z^5 + 19*k^2*z^4/2 + 32*k^2*z^3 - 85*k^2*z^2/4 + 8*k^2*z - 3*k^2/4 + 2*k*z^12 + 2*k*z^11 + 29*k*z^10/2 + 21*k*z^9/2 + 2*k*z^8 - 14*k*z^7 + 47*k*z^6 + 23*k*z^5 - 8*k*z^4 - 24*k*z^3 + 13*k*z^2/2 + 5*k*z/2 - 9*z^10/4 - 9*z^9/2 + 9*z^8/2 + 27*z^7/2 - 27*z^5/2 - 9*z^4/2 + 9*z^3/2 + 9*z^2/4 := by
  exact EVloI_box0 z k (by linarith) (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
lemma EVloII_box0 (z k : ℝ) (h1 : (0:ℝ) ≤ z) (h2 : z ≤ (1:ℝ)) (h3 : (1/5:ℝ) ≤ k) (h4 : k ≤ (2/5:ℝ)) :
    0 ≤ 4*k^3*z^12 + 12*k^3*z^10 + 8*k^3*z^8 - 8*k^3*z^6 - 12*k^3*z^4 - 4*k^3*z^2 - 3*k^2*z^12/4 + 8*k^2*z^11 - 85*k^2*z^10/4 + 32*k^2*z^9 + 19*k^2*z^8/2 + 48*k^2*z^7 - 69*k^2*z^6/2 + 32*k^2*z^5 - 7*k^2*z^4/4 + 8*k^2*z^3 - 49*k^2*z^2/4 - 3*k^2 + 5*k*z^11/2 + 13*k*z^10/2 - 24*k*z^9 - 8*k*z^8 + 23*k*z^7 + 47*k*z^6 - 14*k*z^5 + 2*k*z^4 + 21*k*z^3/2 + 29*k*z^2/2 + 2*k*z + 2*k + 9*z^10/4 + 9*z^9/2 - 9*z^8/2 - 27*z^7/2 + 27*z^5/2 + 9*z^4/2 - 9*z^3/2 - 9*z^2/4 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 140 * Y ^ (12:ℕ) * V ^ (3:ℕ) + 500 * Y ^ (12:ℕ) * U * V ^ (2:ℕ) + 520 * Y ^ (12:ℕ) * U ^ (2:ℕ) * V + 160 * Y ^ (12:ℕ) * U ^ (3:ℕ) + 1880 * X * Y ^ (11:ℕ) * V ^ (3:ℕ) + 6800 * X * Y ^ (11:ℕ) * U * V ^ (2:ℕ) + 7240 * X * Y ^ (11:ℕ) * U ^ (2:ℕ) * V + 2320 * X * Y ^ (11:ℕ) * U ^ (3:ℕ) + 11504 * X ^ (2:ℕ) * Y ^ (10:ℕ) * V ^ (3:ℕ) + 42904 * X ^ (2:ℕ) * Y ^ (10:ℕ) * U * V ^ (2:ℕ) + 47043 * X ^ (2:ℕ) * Y ^ (10:ℕ) * U ^ (2:ℕ) * V + 15627 * X ^ (2:ℕ) * Y ^ (10:ℕ) * U ^ (3:ℕ) + 41400 * X ^ (3:ℕ) * Y ^ (9:ℕ) * V ^ (3:ℕ) + 163290 * X ^ (3:ℕ) * Y ^ (9:ℕ) * U * V ^ (2:ℕ) + 186410 * X ^ (3:ℕ) * Y ^ (9:ℕ) * U ^ (2:ℕ) * V + 64360 * X ^ (3:ℕ) * Y ^ (9:ℕ) * U ^ (3:ℕ) + 98187 * X ^ (4:ℕ) * Y ^ (8:ℕ) * V ^ (3:ℕ) + 420517 * X ^ (4:ℕ) * Y ^ (8:ℕ) * U * V ^ (2:ℕ) + 504849 * X ^ (4:ℕ) * Y ^ (8:ℕ) * U ^ (2:ℕ) * V + 181751 * X ^ (4:ℕ) * Y ^ (8:ℕ) * U ^ (3:ℕ) + 172046 * X ^ (5:ℕ) * Y ^ (7:ℕ) * V ^ (3:ℕ) + 804026 * X ^ (5:ℕ) * Y ^ (7:ℕ) * U * V ^ (2:ℕ) + 1014202 * X ^ (5:ℕ) * Y ^ (7:ℕ) * U ^ (2:ℕ) * V + 379918 * X ^ (5:ℕ) * Y ^ (7:ℕ) * U ^ (3:ℕ) + 260024 * X ^ (6:ℕ) * Y ^ (6:ℕ) * V ^ (3:ℕ) + 1254984 * X ^ (6:ℕ) * Y ^ (6:ℕ) * U * V ^ (2:ℕ) + 1625048 * X ^ (6:ℕ) * Y ^ (6:ℕ) * U ^ (2:ℕ) * V + 625352 * X ^ (6:ℕ) * Y ^ (6:ℕ) * U ^ (3:ℕ) + 367088 * X ^ (7:ℕ) * Y ^ (5:ℕ) * V ^ (3:ℕ) + 1679728 * X ^ (7:ℕ) * Y ^ (5:ℕ) * U * V ^ (2:ℕ) + 2156656 * X ^ (7:ℕ) * Y ^ (5:ℕ) * U ^ (2:ℕ) * V + 837104 * X ^ (7:ℕ) * Y ^ (5:ℕ) * U ^ (3:ℕ) + 432432 * X ^ (8:ℕ) * Y ^ (4:ℕ) * V ^ (3:ℕ) + 1830992 * X ^ (8:ℕ) * Y ^ (4:ℕ) * U * V ^ (2:ℕ) + 2296784 * X ^ (8:ℕ) * Y ^ (4:ℕ) * U ^ (2:ℕ) * V + 891056 * X ^ (8:ℕ) * Y ^ (4:ℕ) * U ^ (3:ℕ) + 360160 * X ^ (9:ℕ) * Y ^ (3:ℕ) * V ^ (3:ℕ) + 1454880 * X ^ (9:ℕ) * Y ^ (3:ℕ) * U * V ^ (2:ℕ) + 1802400 * X ^ (9:ℕ) * Y ^ (3:ℕ) * U ^ (2:ℕ) * V + 702560 * X ^ (9:ℕ) * Y ^ (3:ℕ) * U ^ (3:ℕ) + 188416 * X ^ (10:ℕ) * Y ^ (2:ℕ) * V ^ (3:ℕ) + 754176 * X ^ (10:ℕ) * Y ^ (2:ℕ) * U * V ^ (2:ℕ) + 941312 * X ^ (10:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) * V + 373248 * X ^ (10:ℕ) * Y ^ (2:ℕ) * U ^ (3:ℕ) + 55808 * X ^ (11:ℕ) * Y * V ^ (3:ℕ) + 227328 * X ^ (11:ℕ) * Y * U * V ^ (2:ℕ) + 290816 * X ^ (11:ℕ) * Y * U ^ (2:ℕ) * V + 118784 * X ^ (11:ℕ) * Y * U ^ (3:ℕ) + 7680 * X ^ (12:ℕ) * V ^ (3:ℕ) + 32000 * X ^ (12:ℕ) * U * V ^ (2:ℕ) + 42240 * X ^ (12:ℕ) * U ^ (2:ℕ) * V + 17920 * X ^ (12:ℕ) * U ^ (3:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (z - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1:ℝ) - z))
    (by linarith : (0:ℝ) ≤ (k - (1/5:ℝ))) (by linarith : (0:ℝ) ≤ ((2/5:ℝ) - k))
  have e : (4:ℝ) * (4*k^3*z^12 + 12*k^3*z^10 + 8*k^3*z^8 - 8*k^3*z^6 - 12*k^3*z^4 - 4*k^3*z^2 - 3*k^2*z^12/4 + 8*k^2*z^11 - 85*k^2*z^10/4 + 32*k^2*z^9 + 19*k^2*z^8/2 + 48*k^2*z^7 - 69*k^2*z^6/2 + 32*k^2*z^5 - 7*k^2*z^4/4 + 8*k^2*z^3 - 49*k^2*z^2/4 - 3*k^2 + 5*k*z^11/2 + 13*k*z^10/2 - 24*k*z^9 - 8*k*z^8 + 23*k*z^7 + 47*k*z^6 - 14*k*z^5 + 2*k*z^4 + 21*k*z^3/2 + 29*k*z^2/2 + 2*k*z + 2*k + 9*z^10/4 + 9*z^9/2 - 9*z^8/2 - 27*z^7/2 + 27*z^5/2 + 9*z^4/2 - 9*z^3/2 - 9*z^2/4) = 140 * ((1:ℝ) - z) ^ (12:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 500 * ((1:ℝ) - z) ^ (12:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 520 * ((1:ℝ) - z) ^ (12:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 160 * ((1:ℝ) - z) ^ (12:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 1880 * (z - (0:ℝ)) * ((1:ℝ) - z) ^ (11:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 6800 * (z - (0:ℝ)) * ((1:ℝ) - z) ^ (11:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 7240 * (z - (0:ℝ)) * ((1:ℝ) - z) ^ (11:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 2320 * (z - (0:ℝ)) * ((1:ℝ) - z) ^ (11:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 11504 * (z - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - z) ^ (10:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 42904 * (z - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - z) ^ (10:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 47043 * (z - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - z) ^ (10:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 15627 * (z - (0:ℝ)) ^ (2:ℕ) * ((1:ℝ) - z) ^ (10:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 41400 * (z - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - z) ^ (9:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 163290 * (z - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - z) ^ (9:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 186410 * (z - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - z) ^ (9:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 64360 * (z - (0:ℝ)) ^ (3:ℕ) * ((1:ℝ) - z) ^ (9:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 98187 * (z - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - z) ^ (8:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 420517 * (z - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - z) ^ (8:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 504849 * (z - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - z) ^ (8:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 181751 * (z - (0:ℝ)) ^ (4:ℕ) * ((1:ℝ) - z) ^ (8:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 172046 * (z - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - z) ^ (7:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 804026 * (z - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - z) ^ (7:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 1014202 * (z - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - z) ^ (7:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 379918 * (z - (0:ℝ)) ^ (5:ℕ) * ((1:ℝ) - z) ^ (7:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 260024 * (z - (0:ℝ)) ^ (6:ℕ) * ((1:ℝ) - z) ^ (6:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 1254984 * (z - (0:ℝ)) ^ (6:ℕ) * ((1:ℝ) - z) ^ (6:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 1625048 * (z - (0:ℝ)) ^ (6:ℕ) * ((1:ℝ) - z) ^ (6:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 625352 * (z - (0:ℝ)) ^ (6:ℕ) * ((1:ℝ) - z) ^ (6:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 367088 * (z - (0:ℝ)) ^ (7:ℕ) * ((1:ℝ) - z) ^ (5:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 1679728 * (z - (0:ℝ)) ^ (7:ℕ) * ((1:ℝ) - z) ^ (5:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 2156656 * (z - (0:ℝ)) ^ (7:ℕ) * ((1:ℝ) - z) ^ (5:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 837104 * (z - (0:ℝ)) ^ (7:ℕ) * ((1:ℝ) - z) ^ (5:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 432432 * (z - (0:ℝ)) ^ (8:ℕ) * ((1:ℝ) - z) ^ (4:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 1830992 * (z - (0:ℝ)) ^ (8:ℕ) * ((1:ℝ) - z) ^ (4:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 2296784 * (z - (0:ℝ)) ^ (8:ℕ) * ((1:ℝ) - z) ^ (4:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 891056 * (z - (0:ℝ)) ^ (8:ℕ) * ((1:ℝ) - z) ^ (4:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 360160 * (z - (0:ℝ)) ^ (9:ℕ) * ((1:ℝ) - z) ^ (3:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 1454880 * (z - (0:ℝ)) ^ (9:ℕ) * ((1:ℝ) - z) ^ (3:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 1802400 * (z - (0:ℝ)) ^ (9:ℕ) * ((1:ℝ) - z) ^ (3:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 702560 * (z - (0:ℝ)) ^ (9:ℕ) * ((1:ℝ) - z) ^ (3:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 188416 * (z - (0:ℝ)) ^ (10:ℕ) * ((1:ℝ) - z) ^ (2:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 754176 * (z - (0:ℝ)) ^ (10:ℕ) * ((1:ℝ) - z) ^ (2:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 941312 * (z - (0:ℝ)) ^ (10:ℕ) * ((1:ℝ) - z) ^ (2:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 373248 * (z - (0:ℝ)) ^ (10:ℕ) * ((1:ℝ) - z) ^ (2:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) + 55808 * (z - (0:ℝ)) ^ (11:ℕ) * ((1:ℝ) - z) * ((2/5:ℝ) - k) ^ (3:ℕ) + 227328 * (z - (0:ℝ)) ^ (11:ℕ) * ((1:ℝ) - z) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 290816 * (z - (0:ℝ)) ^ (11:ℕ) * ((1:ℝ) - z) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 118784 * (z - (0:ℝ)) ^ (11:ℕ) * ((1:ℝ) - z) * (k - (1/5:ℝ)) ^ (3:ℕ) + 7680 * (z - (0:ℝ)) ^ (12:ℕ) * ((2/5:ℝ) - k) ^ (3:ℕ) + 32000 * (z - (0:ℝ)) ^ (12:ℕ) * (k - (1/5:ℝ)) * ((2/5:ℝ) - k) ^ (2:ℕ) + 42240 * (z - (0:ℝ)) ^ (12:ℕ) * (k - (1/5:ℝ)) ^ (2:ℕ) * ((2/5:ℝ) - k) + 17920 * (z - (0:ℝ)) ^ (12:ℕ) * (k - (1/5:ℝ)) ^ (3:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 4)).1 hk

set_option maxHeartbeats 4000000 in
lemma EVloII_all (z k : ℝ) (h1 : (0:ℝ) ≤ z) (h2 : z ≤ (1:ℝ)) (h3 : (1/5:ℝ) ≤ k) (h4 : k ≤ (2/5:ℝ)) :
    0 ≤ 4*k^3*z^12 + 12*k^3*z^10 + 8*k^3*z^8 - 8*k^3*z^6 - 12*k^3*z^4 - 4*k^3*z^2 - 3*k^2*z^12/4 + 8*k^2*z^11 - 85*k^2*z^10/4 + 32*k^2*z^9 + 19*k^2*z^8/2 + 48*k^2*z^7 - 69*k^2*z^6/2 + 32*k^2*z^5 - 7*k^2*z^4/4 + 8*k^2*z^3 - 49*k^2*z^2/4 - 3*k^2 + 5*k*z^11/2 + 13*k*z^10/2 - 24*k*z^9 - 8*k*z^8 + 23*k*z^7 + 47*k*z^6 - 14*k*z^5 + 2*k*z^4 + 21*k*z^3/2 + 29*k*z^2/2 + 2*k*z + 2*k + 9*z^10/4 + 9*z^9/2 - 9*z^8/2 - 27*z^7/2 + 27*z^5/2 + 9*z^4/2 - 9*z^3/2 - 9*z^2/4 := by
  exact EVloII_box0 z k (by linarith) (by linarith) (by linarith) (by linarith)

set_option maxHeartbeats 4000000 in
lemma EVP_box0 (Y u : ℝ) (h1 : (-1/2:ℝ) ≤ Y) (h2 : Y ≤ (-1/4:ℝ)) (h3 : (0:ℝ) ≤ u) (h4 : u ≤ (1/4:ℝ)) :
    0 ≤ 270*Y^4 + 90*Y^3 + 270*Y^2*u + 45*Y*u + 18*u^2 + 2/5 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 123392 * Y ^ (4:ℕ) * V ^ (2:ℕ) + 477184 * Y ^ (4:ℕ) * U * V + 376832 * Y ^ (4:ℕ) * U ^ (2:ℕ) + 147968 * X * Y ^ (3:ℕ) * V ^ (2:ℕ) + 929536 * X * Y ^ (3:ℕ) * U * V + 873728 * X * Y ^ (3:ℕ) * U ^ (2:ℕ) + 49152 * X ^ (2:ℕ) * Y ^ (2:ℕ) * V ^ (2:ℕ) + 703104 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U * V + 792192 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) + 3968 * X ^ (3:ℕ) * Y * V ^ (2:ℕ) + 238336 * X ^ (3:ℕ) * Y * U * V + 326528 * X ^ (3:ℕ) * Y * U ^ (2:ℕ) + 992 * X ^ (4:ℕ) * V ^ (2:ℕ) + 30784 * X ^ (4:ℕ) * U * V + 52832 * X ^ (4:ℕ) * U ^ (2:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (Y - (-1/2:ℝ))) (by linarith : (0:ℝ) ≤ ((-1/4:ℝ) - Y))
    (by linarith : (0:ℝ) ≤ (u - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1/4:ℝ) - u))
  have e : (5:ℝ) * (270*Y^4 + 90*Y^3 + 270*Y^2*u + 45*Y*u + 18*u^2 + 2/5) = 123392 * ((-1/4:ℝ) - Y) ^ (4:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 477184 * ((-1/4:ℝ) - Y) ^ (4:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 376832 * ((-1/4:ℝ) - Y) ^ (4:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 147968 * (Y - (-1/2:ℝ)) * ((-1/4:ℝ) - Y) ^ (3:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 929536 * (Y - (-1/2:ℝ)) * ((-1/4:ℝ) - Y) ^ (3:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 873728 * (Y - (-1/2:ℝ)) * ((-1/4:ℝ) - Y) ^ (3:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 49152 * (Y - (-1/2:ℝ)) ^ (2:ℕ) * ((-1/4:ℝ) - Y) ^ (2:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 703104 * (Y - (-1/2:ℝ)) ^ (2:ℕ) * ((-1/4:ℝ) - Y) ^ (2:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 792192 * (Y - (-1/2:ℝ)) ^ (2:ℕ) * ((-1/4:ℝ) - Y) ^ (2:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 3968 * (Y - (-1/2:ℝ)) ^ (3:ℕ) * ((-1/4:ℝ) - Y) * ((1/4:ℝ) - u) ^ (2:ℕ) + 238336 * (Y - (-1/2:ℝ)) ^ (3:ℕ) * ((-1/4:ℝ) - Y) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 326528 * (Y - (-1/2:ℝ)) ^ (3:ℕ) * ((-1/4:ℝ) - Y) * (u - (0:ℝ)) ^ (2:ℕ) + 992 * (Y - (-1/2:ℝ)) ^ (4:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 30784 * (Y - (-1/2:ℝ)) ^ (4:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 52832 * (Y - (-1/2:ℝ)) ^ (4:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 5)).1 hk

set_option maxHeartbeats 4000000 in
lemma EVP_box1 (Y u : ℝ) (h1 : (-1/4:ℝ) ≤ Y) (h2 : Y ≤ (0:ℝ)) (h3 : (0:ℝ) ≤ u) (h4 : u ≤ (1/4:ℝ)) :
    0 ≤ 270*Y^4 + 90*Y^3 + 270*Y^2*u + 45*Y*u + 18*u^2 + 2/5 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 992 * Y ^ (4:ℕ) * V ^ (2:ℕ) + 30784 * Y ^ (4:ℕ) * U * V + 52832 * Y ^ (4:ℕ) * U ^ (2:ℕ) + 3968 * X * Y ^ (3:ℕ) * V ^ (2:ℕ) + 7936 * X * Y ^ (3:ℕ) * U * V + 96128 * X * Y ^ (3:ℕ) * U ^ (2:ℕ) + 49152 * X ^ (2:ℕ) * Y ^ (2:ℕ) * V ^ (2:ℕ) + 11904 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U * V + 100992 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) + 32768 * X ^ (3:ℕ) * Y * V ^ (2:ℕ) + 7936 * X ^ (3:ℕ) * Y * U * V + 67328 * X ^ (3:ℕ) * Y * U ^ (2:ℕ) + 8192 * X ^ (4:ℕ) * V ^ (2:ℕ) + 16384 * X ^ (4:ℕ) * U * V + 31232 * X ^ (4:ℕ) * U ^ (2:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (Y - (-1/4:ℝ))) (by linarith : (0:ℝ) ≤ ((0:ℝ) - Y))
    (by linarith : (0:ℝ) ≤ (u - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1/4:ℝ) - u))
  have e : (5:ℝ) * (270*Y^4 + 90*Y^3 + 270*Y^2*u + 45*Y*u + 18*u^2 + 2/5) = 992 * ((0:ℝ) - Y) ^ (4:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 30784 * ((0:ℝ) - Y) ^ (4:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 52832 * ((0:ℝ) - Y) ^ (4:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 3968 * (Y - (-1/4:ℝ)) * ((0:ℝ) - Y) ^ (3:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 7936 * (Y - (-1/4:ℝ)) * ((0:ℝ) - Y) ^ (3:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 96128 * (Y - (-1/4:ℝ)) * ((0:ℝ) - Y) ^ (3:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 49152 * (Y - (-1/4:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Y) ^ (2:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 11904 * (Y - (-1/4:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Y) ^ (2:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 100992 * (Y - (-1/4:ℝ)) ^ (2:ℕ) * ((0:ℝ) - Y) ^ (2:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 32768 * (Y - (-1/4:ℝ)) ^ (3:ℕ) * ((0:ℝ) - Y) * ((1/4:ℝ) - u) ^ (2:ℕ) + 7936 * (Y - (-1/4:ℝ)) ^ (3:ℕ) * ((0:ℝ) - Y) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 67328 * (Y - (-1/4:ℝ)) ^ (3:ℕ) * ((0:ℝ) - Y) * (u - (0:ℝ)) ^ (2:ℕ) + 8192 * (Y - (-1/4:ℝ)) ^ (4:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 16384 * (Y - (-1/4:ℝ)) ^ (4:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 31232 * (Y - (-1/4:ℝ)) ^ (4:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 5)).1 hk

set_option maxHeartbeats 4000000 in
lemma EVP_box2 (Y u : ℝ) (h1 : (0:ℝ) ≤ Y) (h2 : Y ≤ (1/2:ℝ)) (h3 : (0:ℝ) ≤ u) (h4 : u ≤ (1/4:ℝ)) :
    0 ≤ 270*Y^4 + 90*Y^3 + 270*Y^2*u + 45*Y*u + 18*u^2 + 2/5 := by
  have key : ∀ X Y U V : ℝ, 0 ≤ X → 0 ≤ Y → 0 ≤ U → 0 ≤ V →
      0 ≤ 512 * Y ^ (4:ℕ) * V ^ (2:ℕ) + 1024 * Y ^ (4:ℕ) * U * V + 1952 * Y ^ (4:ℕ) * U ^ (2:ℕ) + 2048 * X * Y ^ (3:ℕ) * V ^ (2:ℕ) + 11296 * X * Y ^ (3:ℕ) * U * V + 15008 * X * Y ^ (3:ℕ) * U ^ (2:ℕ) + 3072 * X ^ (2:ℕ) * Y ^ (2:ℕ) * V ^ (2:ℕ) + 49344 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U * V + 54912 * X ^ (2:ℕ) * Y ^ (2:ℕ) * U ^ (2:ℕ) + 16448 * X ^ (3:ℕ) * Y * V ^ (2:ℕ) + 97696 * X ^ (3:ℕ) * Y * U * V + 87008 * X ^ (3:ℕ) * Y * U ^ (2:ℕ) + 36512 * X ^ (4:ℕ) * V ^ (2:ℕ) + 101824 * X ^ (4:ℕ) * U * V + 66752 * X ^ (4:ℕ) * U ^ (2:ℕ) := by
    intro X Y U V hX hY hU hV; positivity
  have hk := key _ _ _ _ (by linarith : (0:ℝ) ≤ (Y - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1/2:ℝ) - Y))
    (by linarith : (0:ℝ) ≤ (u - (0:ℝ))) (by linarith : (0:ℝ) ≤ ((1/4:ℝ) - u))
  have e : (5:ℝ) * (270*Y^4 + 90*Y^3 + 270*Y^2*u + 45*Y*u + 18*u^2 + 2/5) = 512 * ((1/2:ℝ) - Y) ^ (4:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 1024 * ((1/2:ℝ) - Y) ^ (4:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 1952 * ((1/2:ℝ) - Y) ^ (4:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 2048 * (Y - (0:ℝ)) * ((1/2:ℝ) - Y) ^ (3:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 11296 * (Y - (0:ℝ)) * ((1/2:ℝ) - Y) ^ (3:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 15008 * (Y - (0:ℝ)) * ((1/2:ℝ) - Y) ^ (3:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 3072 * (Y - (0:ℝ)) ^ (2:ℕ) * ((1/2:ℝ) - Y) ^ (2:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 49344 * (Y - (0:ℝ)) ^ (2:ℕ) * ((1/2:ℝ) - Y) ^ (2:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 54912 * (Y - (0:ℝ)) ^ (2:ℕ) * ((1/2:ℝ) - Y) ^ (2:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) + 16448 * (Y - (0:ℝ)) ^ (3:ℕ) * ((1/2:ℝ) - Y) * ((1/4:ℝ) - u) ^ (2:ℕ) + 97696 * (Y - (0:ℝ)) ^ (3:ℕ) * ((1/2:ℝ) - Y) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 87008 * (Y - (0:ℝ)) ^ (3:ℕ) * ((1/2:ℝ) - Y) * (u - (0:ℝ)) ^ (2:ℕ) + 36512 * (Y - (0:ℝ)) ^ (4:ℕ) * ((1/4:ℝ) - u) ^ (2:ℕ) + 101824 * (Y - (0:ℝ)) ^ (4:ℕ) * (u - (0:ℝ)) * ((1/4:ℝ) - u) + 66752 * (Y - (0:ℝ)) ^ (4:ℕ) * (u - (0:ℝ)) ^ (2:ℕ) := by ring
  rw [← e] at hk
  exact (mul_nonneg_iff_of_pos_left (by norm_num : (0:ℝ) < 5)).1 hk

set_option maxHeartbeats 4000000 in
lemma EVP_all (Y u : ℝ) (h1 : (-1/2:ℝ) ≤ Y) (h2 : Y ≤ (1/2:ℝ)) (h3 : (0:ℝ) ≤ u) (h4 : u ≤ (1/4:ℝ)) :
    0 ≤ 270*Y^4 + 90*Y^3 + 270*Y^2*u + 45*Y*u + 18*u^2 + 2/5 := by
  rcases le_total Y (0:ℝ) with h1 | h1
  · rcases le_total Y (-1/4:ℝ) with h2 | h2
    · exact EVP_box0 Y u (by linarith) (by linarith) (by linarith) (by linarith)
    · exact EVP_box1 Y u (by linarith) (by linarith) (by linarith) (by linarith)
  · exact EVP_box2 Y u (by linarith) (by linarith) (by linarith) (by linarith)



/-- The odd quintic multiplier profile `ψ_k(y) = k y + 9 y^5`. -/
noncomputable def psi6 (k y : ℝ) : ℝ := k * y + 9 * y ^ 5

lemma psi6_neg (k y : ℝ) : psi6 k (-y) = - psi6 k y := by unfold psi6; ring

lemma coreI_lo (z k r : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) (k0 : 1/5 ≤ k) (k1 : k ≤ 2/5) (hr0 : 0 ≤ r)
    (hr : z ≤ r * (2 * k + (1 - 2 * k) * z)) :
    (1 / (1 + r)) ^ 2 ≤ 1 / 4 + 2 * psi6 k (1 / (1 + z ^ 2) - 1 / 2) * (1 / (1 + z ^ 2)) := by
  have hL : 0 < 2 * k + (1 - 2 * k) * z := by nlinarith
  have hD : 0 < (2 * k + (1 - 2 * k) * z + z) := by positivity
  have h1z : 0 < 1 + z ^ 2 := by positivity
  have step1 : 1 / (1 + r) ≤ (2 * k + (1 - 2 * k) * z) / (2 * k + (1 - 2 * k) * z + z) := by
    rw [div_le_div_iff₀ (by linarith) hD]; nlinarith
  have step2 := pow_le_pow_left₀ (by positivity) step1 2
  have hQ := EVloI_all z k hz0.le hz1 k0 k1
  have e : 1 / 4 + 2 * psi6 k (1 / (1 + z ^ 2) - 1 / 2) * (1 / (1 + z ^ 2)) - ((2 * k + (1 - 2 * k) * z) / (2 * k + (1 - 2 * k) * z + z)) ^ 2
      = (1 - z) ^ 2 * (-4*k^3*z^10 - 12*k^3*z^8 - 8*k^3*z^6 + 8*k^3*z^4 + 12*k^3*z^2 + 4*k^3 - 3*k^2*z^12 - 49*k^2*z^10/4 + 8*k^2*z^9 - 7*k^2*z^8/4 + 32*k^2*z^7 - 69*k^2*z^6/2 + 48*k^2*z^5 + 19*k^2*z^4/2 + 32*k^2*z^3 - 85*k^2*z^2/4 + 8*k^2*z - 3*k^2/4 + 2*k*z^12 + 2*k*z^11 + 29*k*z^10/2 + 21*k*z^9/2 + 2*k*z^8 - 14*k*z^7 + 47*k*z^6 + 23*k*z^5 - 8*k*z^4 - 24*k*z^3 + 13*k*z^2/2 + 5*k*z/2 - 9*z^10/4 - 9*z^9/2 + 9*z^8/2 + 27*z^7/2 - 27*z^5/2 - 9*z^4/2 + 9*z^3/2 + 9*z^2/4) / (1 * (1 + z ^ 2) ^ 6 * (2 * k + (1 - 2 * k) * z + z) ^ 2) := by
    have n1 := hD.ne'; have n2 := h1z.ne'
    unfold psi6
    generalize hDD : (2 * k + (1 - 2 * k) * z + z) = DD at n1 ⊢
    field_simp
    subst hDD
    ring
  have hnn : 0 ≤ (1 - z) ^ 2 * (-4*k^3*z^10 - 12*k^3*z^8 - 8*k^3*z^6 + 8*k^3*z^4 + 12*k^3*z^2 + 4*k^3 - 3*k^2*z^12 - 49*k^2*z^10/4 + 8*k^2*z^9 - 7*k^2*z^8/4 + 32*k^2*z^7 - 69*k^2*z^6/2 + 48*k^2*z^5 + 19*k^2*z^4/2 + 32*k^2*z^3 - 85*k^2*z^2/4 + 8*k^2*z - 3*k^2/4 + 2*k*z^12 + 2*k*z^11 + 29*k*z^10/2 + 21*k*z^9/2 + 2*k*z^8 - 14*k*z^7 + 47*k*z^6 + 23*k*z^5 - 8*k*z^4 - 24*k*z^3 + 13*k*z^2/2 + 5*k*z/2 - 9*z^10/4 - 9*z^9/2 + 9*z^8/2 + 27*z^7/2 - 27*z^5/2 - 9*z^4/2 + 9*z^3/2 + 9*z^2/4) / (1 * (1 + z ^ 2) ^ 6 * (2 * k + (1 - 2 * k) * z + z) ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hQ) (by positivity)
  linarith

lemma coreII_lo (z k r : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) (k0 : 1/5 ≤ k) (k1 : k ≤ 2/5) (hr0 : 0 ≤ r)
    (hr : r ≤ 2 * k * z + 1 - 2 * k) :
    (r / (1 + r)) ^ 2 ≤ 1 / 4 - 2 * psi6 k (1 / (1 + z ^ 2) - 1 / 2) * (1 - 1 / (1 + z ^ 2)) := by
  have hU : 0 ≤ 2 * k * z + 1 - 2 * k := by nlinarith
  have hD : 0 < (1 + (2 * k * z + 1 - 2 * k)) := by linarith
  have h1z : 0 < 1 + z ^ 2 := by positivity
  have step1 : r / (1 + r) ≤ (2 * k * z + 1 - 2 * k) / (1 + (2 * k * z + 1 - 2 * k)) := by
    rw [div_le_div_iff₀ (by linarith) hD]; nlinarith
  have step2 := pow_le_pow_left₀ (by positivity) step1 2
  have hQ := EVloII_all z k hz0.le hz1 k0 k1
  have e : 1 / 4 - 2 * psi6 k (1 / (1 + z ^ 2) - 1 / 2) * (1 - 1 / (1 + z ^ 2)) - ((2 * k * z + 1 - 2 * k) / (1 + (2 * k * z + 1 - 2 * k))) ^ 2
      = (1 - z) ^ 2 * (4*k^3*z^12 + 12*k^3*z^10 + 8*k^3*z^8 - 8*k^3*z^6 - 12*k^3*z^4 - 4*k^3*z^2 - 3*k^2*z^12/4 + 8*k^2*z^11 - 85*k^2*z^10/4 + 32*k^2*z^9 + 19*k^2*z^8/2 + 48*k^2*z^7 - 69*k^2*z^6/2 + 32*k^2*z^5 - 7*k^2*z^4/4 + 8*k^2*z^3 - 49*k^2*z^2/4 - 3*k^2 + 5*k*z^11/2 + 13*k*z^10/2 - 24*k*z^9 - 8*k*z^8 + 23*k*z^7 + 47*k*z^6 - 14*k*z^5 + 2*k*z^4 + 21*k*z^3/2 + 29*k*z^2/2 + 2*k*z + 2*k + 9*z^10/4 + 9*z^9/2 - 9*z^8/2 - 27*z^7/2 + 27*z^5/2 + 9*z^4/2 - 9*z^3/2 - 9*z^2/4) / (1 * (1 + z ^ 2) ^ 6 * (1 + (2 * k * z + 1 - 2 * k)) ^ 2) := by
    have n1 := hD.ne'; have n2 := h1z.ne'
    unfold psi6
    generalize hDD : (1 + (2 * k * z + 1 - 2 * k)) = DD at n1 ⊢
    field_simp
    subst hDD
    ring
  have hnn : 0 ≤ (1 - z) ^ 2 * (4*k^3*z^12 + 12*k^3*z^10 + 8*k^3*z^8 - 8*k^3*z^6 - 12*k^3*z^4 - 4*k^3*z^2 - 3*k^2*z^12/4 + 8*k^2*z^11 - 85*k^2*z^10/4 + 32*k^2*z^9 + 19*k^2*z^8/2 + 48*k^2*z^7 - 69*k^2*z^6/2 + 32*k^2*z^5 - 7*k^2*z^4/4 + 8*k^2*z^3 - 49*k^2*z^2/4 - 3*k^2 + 5*k*z^11/2 + 13*k*z^10/2 - 24*k*z^9 - 8*k*z^8 + 23*k*z^7 + 47*k*z^6 - 14*k*z^5 + 2*k*z^4 + 21*k*z^3/2 + 29*k*z^2/2 + 2*k*z + 2*k + 9*z^10/4 + 9*z^9/2 - 9*z^8/2 - 27*z^7/2 + 27*z^5/2 + 9*z^4/2 - 9*z^3/2 - 9*z^2/4) / (1 * (1 + z ^ 2) ^ 6 * (1 + (2 * k * z + 1 - 2 * k)) ^ 2) :=
    div_nonneg (mul_nonneg (sq_nonneg _) hQ) (by positivity)
  linarith


lemma young_up (x k : ℝ) (hx : 0 < x) (k0 : 0 ≤ k) (k1 : k ≤ 1) : x ^ k ≤ k * x + 1 - k := by
  have h := Real.geom_mean_le_arith_mean2_weighted k0 (by linarith : (0:ℝ) ≤ 1 - k) hx.le
    zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h
  linarith

lemma young_lo (x k : ℝ) (hx : 0 < x) (k0 : 0 ≤ k) (k1 : k ≤ 1) :
    x ≤ x ^ k * (k + (1 - k) * x) := by
  have h := Real.geom_mean_le_arith_mean2_weighted (by linarith : (0:ℝ) ≤ 1 - k) k0 hx.le
    zero_le_one (by ring)
  rw [Real.one_rpow, mul_one, mul_one] at h
  have e : x = x ^ k * x ^ (1 - k) := by
    rw [← Real.rpow_add hx, show k + (1 - k) = (1:ℝ) by ring, Real.rpow_one]
  calc x = x ^ k * x ^ (1 - k) := e
    _ ≤ x ^ k * (k + (1 - k) * x) :=
        mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hx.le _)

lemma young_upper (x c : ℝ) (hx : 0 < x) (c0 : 0 ≤ c) (c1 : c ≤ 1) :
    x ^ (1 + c) ≤ x * (c * x + 1 - c) := by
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

lemma coreI (z k r : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) (k0 : 1/5 ≤ k) (k1 : k ≤ 2/5)
    (hr : r = z ^ (2 * k)) :
    (1 / (1 + r)) ^ 2 ≤ 1 / 4 + 2 * psi6 k (1 / (1 + z ^ 2) - 1 / 2) * (1 / (1 + z ^ 2)) := by
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.rpow_nonneg hz0.le _
  have hy := young_lo z (2 * k) hz0 (by linarith) (by linarith)
  rw [← hr] at hy
  exact coreI_lo z k r hz0 hz1 k0 k1 hr0 hy

lemma coreII (z k r : ℝ) (hz0 : 0 < z) (hz1 : z ≤ 1) (k0 : 1/5 ≤ k) (k1 : k ≤ 2/5)
    (hr : r = z ^ (2 * k)) :
    (r / (1 + r)) ^ 2 ≤ 1 / 4 - 2 * psi6 k (1 / (1 + z ^ 2) - 1 / 2) * (1 - 1 / (1 + z ^ 2)) := by
  have hr0 : 0 ≤ r := by rw [hr]; exact Real.rpow_nonneg hz0.le _
  have hy := young_up z (2 * k) hz0 (by linarith) (by linarith)
  rw [← hr] at hy
  exact coreII_lo z k r hz0 hz1 k0 k1 hr0 hy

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

lemma sqrt_data {A : ℝ} (hA0 : 0 < A) (hA1 : 1/2 ≤ A) (h : A < 1) (k : ℝ) :
    ∃ z : ℝ, 0 < z ∧ z ≤ 1 ∧ A = 1 / (1 + z ^ 2) ∧ (1 - A) ^ k = z ^ (2 * k) * A ^ k := by
  set x := (1 - A) / A with hx
  have hx0 : 0 < x := div_pos (by linarith) hA0
  have hx1 : x ≤ 1 := by rw [hx, div_le_one hA0]; linarith
  have hxA : 1 - A = x * A := by rw [hx]; field_simp
  refine ⟨Real.sqrt x, Real.sqrt_pos.2 hx0, ?_, ?_, ?_⟩
  · rw [show (1:ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt hx1
  · rw [Real.sq_sqrt hx0.le]; field_simp; linarith
  · rw [hxA, Real.mul_rpow hx0.le hA0.le]
    congr 1
    rw [Real.rpow_mul (Real.sqrt_nonneg x), show (2:ℝ) = ((2:ℕ):ℝ) by norm_num, Real.rpow_natCast,
      Real.sq_sqrt hx0.le]

lemma keyHi1 {k A : ℝ} (k0 : 1/5 ≤ k) (k1 : k ≤ 2/5) (hA1 : 1/2 ≤ A) (hA2 : A ≤ 1) :
    T k A ^ 2 ≤ 1 / 4 + 2 * psi6 k (A - 1 / 2) * A := by
  have hk : 0 < k := by linarith
  rcases eq_or_lt_of_le hA2 with h | h
  · rw [h]; unfold T psi6
    rw [sub_self, Real.zero_rpow hk.ne', Real.one_rpow]; norm_num; nlinarith
  · have hA0 : 0 < A := by linarith
    obtain ⟨z, hz0, hz1, hAz, hpow⟩ := sqrt_data hA0 hA1 h k
    have hu : 0 < A ^ k := Real.rpow_pos_of_pos hA0 k
    have hT : T k A = 1 / (1 + z ^ (2 * k)) := by
      unfold T; rw [hpow]; field_simp
    rw [hT, hAz]
    exact coreI z k _ hz0 hz1 k0 k1 rfl

lemma keyHi2 {k A : ℝ} (k0 : 1/5 ≤ k) (k1 : k ≤ 2/5) (hA1 : 1/2 ≤ A) (hA2 : A ≤ 1) :
    (1 - T k A) ^ 2 ≤ 1 / 4 - 2 * psi6 k (A - 1 / 2) * (1 - A) := by
  have hk : 0 < k := by linarith
  rcases eq_or_lt_of_le hA2 with h | h
  · rw [h]; unfold T
    rw [sub_self, Real.zero_rpow hk.ne', Real.one_rpow]; norm_num
  · have hA0 : 0 < A := by linarith
    obtain ⟨z, hz0, hz1, hAz, hpow⟩ := sqrt_data hA0 hA1 h k
    have hu : 0 < A ^ k := Real.rpow_pos_of_pos hA0 k
    have hT : 1 - T k A = z ^ (2 * k) / (1 + z ^ (2 * k)) := by
      unfold T; rw [hpow]; field_simp; ring
    rw [hT, hAz]
    exact coreII z k _ hz0 hz1 k0 k1 rfl

lemma key {k A : ℝ} (k0 : 1/5 ≤ k) (k1 : k ≤ 2/5) (hA : A ∈ Set.Icc (0:ℝ) 1) :
    T k A ^ 2 ≤ 1 / 4 + 2 * psi6 k (A - 1 / 2) * A := by
  rcases le_total (1/2) A with h | h
  · exact keyHi1 k0 k1 h hA.2
  · have hB : 1 - A ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hA.2], by linarith [hA.1]⟩
    have k2 := keyHi2 k0 k1 (by linarith : 1/2 ≤ 1 - A) (by linarith [hA.1])
    have hc := T_compl (by linarith : (0:ℝ) < k) hB
    rw [show (1:ℝ) - (1 - A) = A by ring] at hc
    have e1 : psi6 k (1 - A - 1 / 2) = - psi6 k (A - 1 / 2) := by
      rw [show 1 - A - 1 / 2 = -(A - 1 / 2) by ring, psi6_neg]
    rw [e1, show (1:ℝ) - (1 - A) = A by ring, ← hc] at k2
    linarith

noncomputable def phiZ (k x : ℝ) : ℝ := - psi6 k (x - 1 / 2)

lemma phiZ_compl (k x : ℝ) : phiZ k (1 - x) = - phiZ k x := by unfold phiZ psi6; ring

lemma q0gen {k a b : ℝ} (k0 : 1/5 ≤ k) (k1 : k ≤ 2/5) (ha : a ∈ Set.Icc (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    T k ((a + b) / 2) ^ 2 ≤ 1 / 4 - phiZ k a * a - phiZ k b * b := by
  obtain ⟨a0, a1⟩ := ha; obtain ⟨b0, b1⟩ := hb
  have h := key k0 k1 (⟨by linarith, by linarith⟩ : (a + b) / 2 ∈ Set.Icc (0:ℝ) 1)
  have hP := EVP_all ((a + b) / 2 - 1 / 2) (((a - b) / 2) ^ 2) (by linarith) (by linarith)
    (by positivity) (by nlinarith)
  have e : (- phiZ k a * a - phiZ k b * b) - 2 * psi6 k ((a + b) / 2 - 1 / 2) * ((a + b) / 2)
      = ((a - b) / 2) ^ 2 * ((270*((a + b) / 2 - 1 / 2)^4 + 90*((a + b) / 2 - 1 / 2)^3 + 270*((a + b) / 2 - 1 / 2)^2*(((a - b) / 2) ^ 2) + 45*((a + b) / 2 - 1 / 2)*(((a - b) / 2) ^ 2) + 18*(((a - b) / 2) ^ 2)^2 + 2/5) + (2 * k - 2 / 5)) := by
    unfold phiZ psi6; ring
  have hnn : 0 ≤ ((a - b) / 2) ^ 2 * ((270*((a + b) / 2 - 1 / 2)^4 + 90*((a + b) / 2 - 1 / 2)^3 + 270*((a + b) / 2 - 1 / 2)^2*(((a - b) / 2) ^ 2) + 45*((a + b) / 2 - 1 / 2)*(((a - b) / 2) ^ 2) + 18*(((a - b) / 2) ^ 2)^2 + 2/5) + (2 * k - 2 / 5)) :=
    mul_nonneg (sq_nonneg _) (add_nonneg hP (by linarith))
  linarith

lemma minimax_of_eq (k : ℝ) (k0 : 1/5 ≤ k) (k1 : k ≤ 2/5) (f : ℝ → ℝ → ℝ)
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
  refine le_antisymm ((RegGen_multiplier_certificate.{u}).1 f (phiZ k) 1 hagg hfm
    (by unfold phiZ psi6; fun_prop) ?_ ?_) ?_
  · intro x hx
    obtain ⟨h0, h1⟩ := hx
    set y := x - 1 / 2 with hy
    have hy1 : |y| ≤ 1 / 2 := abs_le.2 ⟨by linarith, by linarith⟩
    have hy5 : |y ^ 5| ≤ 1 / 32 := by
      rw [abs_pow]
      calc |y| ^ 5 ≤ (1 / 2) ^ 5 := pow_le_pow_left₀ (abs_nonneg y) hy1 5
        _ = 1 / 32 := by norm_num
    have e : phiZ k x = -(k * y) - 9 * y ^ 5 := by unfold phiZ psi6; rw [hy]; ring
    rw [e, abs_le]
    have a1 := abs_le.1 hy1; have a5 := abs_le.1 hy5
    constructor <;> nlinarith
  · intro a ha b hb
    have ha' : 1 - a ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
    have hb' : 1 - b ∈ Set.Icc (0:ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
    rw [hf]
    constructor
    · exact q0gen k0 k1 ha hb
    · have h := q0gen k0 k1 ha' hb'
      rw [phiZ_compl, phiZ_compl, show (1 - a + (1 - b)) / 2 = 1 - (a + b) / 2 by ring,
        T_compl hk (hmid a ha b hb)] at h
      linarith
  · have e : f (1 / 2) (1 / 2) = 1 / 2 := by
      rw [hf, show ((1:ℝ) / 2 + 1 / 2) / 2 = 1 / 2 by norm_num]
      exact T_half hk
    have h := (RegGen_ge_diag.{u} f (1 / 2) ⟨by norm_num, by norm_num⟩).2
    refine le_trans (EReal.coe_le_coe_iff.2 ?_) h
    rw [e]; norm_num

end ExtVLow

/-- **Strong shrinkage of the average.** The aggregator
`f(x₁,x₂) = A^k / (A^k + (1-A)^k)` with `A = (x₁+x₂)/2` is general-minimax for every
exponent `k ∈ [1/5, 2/5]`. -/
theorem RegGen_antiextremized_pool_vlow_aux :
    ∀ k : ℝ, 1/5 ≤ k → k ≤ 2/5 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) :=
  fun k k0 k1 => ExtVLow.minimax_of_eq k k0 k1 _ (fun _ _ => rfl)

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution :
    ∀ k : ℝ, 1/5 ≤ k → k ≤ 2/5 →
      RegGen.{u} (fun x₁ x₂ => ((x₁ + x₂) / 2) ^ k / (((x₁ + x₂) / 2) ^ k + (1 - (x₁ + x₂) / 2) ^ k))
        = ((1 / 4 : ℝ) : EReal) :=
  RegGen_antiextremized_pool_vlow_aux.{u}
