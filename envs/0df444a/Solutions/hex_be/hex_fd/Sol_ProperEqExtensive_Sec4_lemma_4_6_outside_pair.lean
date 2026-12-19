-- Prove2me | solution 1 for ProperEqExtensive.Sec4.lemma_4_6_outside_pair
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:33:23.771214+00:00
-- url     : https://prove2.me/submissions/c2341057-43e0-4b8b-aa49-06adc5184c91

import Mathlib

namespace ProperEqExtensive.Sec4

theorem lemma_4_6_outside_pair' (D ε X Y : ℝ) (hD : 0 < D) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hX : 0 ≤ X) (hXY : X ≤ Y) (k k' : ℕ) (hk : k' + 1 ≤ k) :
    X / D * ε ^ k ≤ ε * (Y / D * ε ^ k') := by
  have h1 : ε ^ k ≤ ε ^ (k' + 1) := pow_le_pow_of_le_one hε0.le hε1 hk
  have h2 : X / D ≤ Y / D := div_le_div_of_nonneg_right hXY hD.le
  have h3 : 0 ≤ X / D := div_nonneg hX hD.le
  have h4 : 0 ≤ ε ^ (k' + 1) := (pow_pos hε0 _).le
  calc X / D * ε ^ k ≤ X / D * ε ^ (k' + 1) := mul_le_mul_of_nonneg_left h1 h3
    _ ≤ Y / D * ε ^ (k' + 1) := mul_le_mul_of_nonneg_right h2 h4
    _ = ε * (Y / D * ε ^ k') := by ring

end ProperEqExtensive.Sec4

theorem solution (D ε X Y : ℝ) (hD : 0 < D) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hX : 0 ≤ X) (hXY : X ≤ Y) (k k' : ℕ) (hk : k' + 1 ≤ k) :
    X / D * ε ^ k ≤ ε * (Y / D * ε ^ k') :=
  ProperEqExtensive.Sec4.lemma_4_6_outside_pair' D ε X Y hD hε0 hε1 hX hXY k k' hk
