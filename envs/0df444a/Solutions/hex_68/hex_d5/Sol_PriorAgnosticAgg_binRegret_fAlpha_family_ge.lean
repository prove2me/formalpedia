-- Prove2me | solution 1 for PriorAgnosticAgg.binRegret_fAlpha_family_ge
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T19:13:21.976502+00:00
-- url     : https://prove2.me/submissions/f5aefdfb-7ff5-4c22-9725-19d85d4471fb

import Mathlib
import Definitions.hex_72.hex_9e.Def_PriorAgnosticAgg_fAlpha
import Definitions.hex_d4.hex_a2.Def_PriorAgnosticAgg_binRegret
import Theorems.hex_af.hex_12.Thm_PriorAgnosticAgg_binRegret_le_Reg_two

universe u

namespace PriorAgnosticAgg

lemma rpow_pow_two (n : ℕ) (α : ℝ) : ((2:ℝ) ^ n) ^ α = ((2:ℝ) ^ α) ^ n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm, Real.rpow_mul (by norm_num),
    Real.rpow_natCast]

lemma fA_HH (α : ℝ) : fAlpha α (8/9) (8/9) = ((2:ℝ)^α)^6 / (((2:ℝ)^α)^6 + 1) := by
  have hs : 0 < (2:ℝ)^α := Real.rpow_pos_of_pos (by norm_num) _
  unfold fAlpha
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
  rw [show ((1:ℝ) - 8/9) / (8/9) = ((2:ℝ)^3)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
    rpow_pow_two]
  field_simp

lemma fA_HL (α : ℝ) : fAlpha α (8/9) (1/5) = (2:ℝ)^α / ((2:ℝ)^α + 1) := by
  have hs : 0 < (2:ℝ)^α := Real.rpow_pos_of_pos (by norm_num) _
  unfold fAlpha
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
  rw [show ((1:ℝ) - 8/9) / (8/9) = ((2:ℝ)^3)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
    rpow_pow_two, show ((1:ℝ) - 1/5) / (1/5) = (2:ℝ)^2 by norm_num, rpow_pow_two]
  field_simp

lemma fA_LH (α : ℝ) : fAlpha α (1/5) (8/9) = (2:ℝ)^α / ((2:ℝ)^α + 1) := by
  have hs : 0 < (2:ℝ)^α := Real.rpow_pos_of_pos (by norm_num) _
  unfold fAlpha
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
  rw [show ((1:ℝ) - 8/9) / (8/9) = ((2:ℝ)^3)⁻¹ by norm_num, Real.inv_rpow (by norm_num),
    rpow_pow_two, show ((1:ℝ) - 1/5) / (1/5) = (2:ℝ)^2 by norm_num, rpow_pow_two]
  field_simp

lemma fA_LL (α : ℝ) : fAlpha α (1/5) (1/5) = 1 / (1 + ((2:ℝ)^α)^4) := by
  have hs : 0 < (2:ℝ)^α := Real.rpow_pos_of_pos (by norm_num) _
  unfold fAlpha
  rw [if_neg (by norm_num), if_neg (by norm_num), if_neg (by norm_num)]
  rw [show ((1:ℝ) - 1/5) / (1/5) = (2:ℝ)^2 by norm_num, rpow_pow_two]
  ring

lemma binRegret_fam (α : ℝ) :
    binRegret (fAlpha α) (1/5) 1 (3/5) (15/62) 1 (15/62) 1
      = 5991/9610 * (((2:ℝ)^α)^6 / (((2:ℝ)^α)^6 + 1) - 1937/1997) ^ 2
        + 141/961 * ((2:ℝ)^α / ((2:ℝ)^α + 1) - 1/5) ^ 2
        + 2209/9610 * (1 / (1 + ((2:ℝ)^α)^4) - 1/5) ^ 2 := by
  unfold binRegret
  simp only [Fintype.sum_bool, lik, if_true, Bool.false_eq_true, if_false]
  norm_num [wavg]
  rw [fA_HH, fA_HL, fA_LH, fA_LL]
  ring

lemma lb_below {x hi t : ℝ} (h : x ≤ hi) (hc : hi ≤ t) : (t - hi) ^ 2 ≤ (x - t) ^ 2 := by nlinarith
lemma lb_above {x lo t : ℝ} (h : lo ≤ x) (hc : t ≤ lo) : (lo - t) ^ 2 ≤ (x - t) ^ 2 := by nlinarith

lemma F1_le {a s : ℝ} (ha : 0 ≤ a) (h : a ≤ s) : a ^ 6 / (a ^ 6 + 1) ≤ s ^ 6 / (s ^ 6 + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ ha h 6]
lemma F2_le {a s : ℝ} (ha : 0 ≤ a) (h : a ≤ s) : a / (a + 1) ≤ s / (s + 1) := by
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  nlinarith
lemma F3_le {a s : ℝ} (ha : 0 ≤ a) (h : a ≤ s) : 1 / (1 + s ^ 4) ≤ 1 / (1 + a ^ 4) := by
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [pow_le_pow_left₀ ha h 4]

set_option maxHeartbeats 4000000 in
lemma G_ge (s : ℝ) (hs1 : 1 ≤ s) (hs2 : s ≤ 2) :
    (101/4000:ℝ) ≤ 5991/9610 * (s ^ 6 / (s ^ 6 + 1) - 1937/1997) ^ 2
        + 141/961 * (s / (s + 1) - 1/5) ^ 2 + 2209/9610 * (1 / (1 + s ^ 4) - 1/5) ^ 2 := by
  rcases le_total s (5/4:ℝ) with h1 | h1
  · have e1 := lb_below (F1_le (by linarith) h1) (by norm_num : (5/4:ℝ)^6/((5/4:ℝ)^6+1) ≤ (1937/1997:ℝ))
    have e2 := lb_above (F2_le (by norm_num) hs1) (by norm_num : (1/5:ℝ) ≤ (1:ℝ)/((1:ℝ)+1))
    have e3 := lb_above (F3_le (by linarith) h1) (by norm_num : (1/5:ℝ) ≤ 1/(1+(5/4:ℝ)^4))
    have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (5/4:ℝ)^6/((5/4:ℝ)^6+1))^2 + 141/961*((1:ℝ)/((1:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*(1/(1+(5/4:ℝ)^4) - (1/5:ℝ))^2 := by norm_num
    linarith [e1, e2, e3, num]
  · rcases le_total s (21/16:ℝ) with h2 | h2
    · have e1 := lb_below (F1_le (by linarith) h2) (by norm_num : (21/16:ℝ)^6/((21/16:ℝ)^6+1) ≤ (1937/1997:ℝ))
      have e2 := lb_above (F2_le (by norm_num) h1) (by norm_num : (1/5:ℝ) ≤ (5/4:ℝ)/((5/4:ℝ)+1))
      have e3 := lb_above (F3_le (by linarith) h2) (by norm_num : (1/5:ℝ) ≤ 1/(1+(21/16:ℝ)^4))
      have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (21/16:ℝ)^6/((21/16:ℝ)^6+1))^2 + 141/961*((5/4:ℝ)/((5/4:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*(1/(1+(21/16:ℝ)^4) - (1/5:ℝ))^2 := by norm_num
      linarith [e1, e2, e3, num]
    · rcases le_total s (11/8:ℝ) with h3 | h3
      · have e1 := lb_below (F1_le (by linarith) h3) (by norm_num : (11/8:ℝ)^6/((11/8:ℝ)^6+1) ≤ (1937/1997:ℝ))
        have e2 := lb_above (F2_le (by norm_num) h2) (by norm_num : (1/5:ℝ) ≤ (21/16:ℝ)/((21/16:ℝ)+1))
        have e3 := lb_above (F3_le (by linarith) h3) (by norm_num : (1/5:ℝ) ≤ 1/(1+(11/8:ℝ)^4))
        have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (11/8:ℝ)^6/((11/8:ℝ)^6+1))^2 + 141/961*((21/16:ℝ)/((21/16:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*(1/(1+(11/8:ℝ)^4) - (1/5:ℝ))^2 := by norm_num
        linarith [e1, e2, e3, num]
      · rcases le_total s (45/32:ℝ) with h4 | h4
        · have e1 := lb_below (F1_le (by linarith) h4) (by norm_num : (45/32:ℝ)^6/((45/32:ℝ)^6+1) ≤ (1937/1997:ℝ))
          have e2 := lb_above (F2_le (by norm_num) h3) (by norm_num : (1/5:ℝ) ≤ (11/8:ℝ)/((11/8:ℝ)+1))
          have e3 := lb_above (F3_le (by linarith) h4) (by norm_num : (1/5:ℝ) ≤ 1/(1+(45/32:ℝ)^4))
          have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (45/32:ℝ)^6/((45/32:ℝ)^6+1))^2 + 141/961*((11/8:ℝ)/((11/8:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*(1/(1+(45/32:ℝ)^4) - (1/5:ℝ))^2 := by norm_num
          linarith [e1, e2, e3, num]
        · rcases le_total s (91/64:ℝ) with h5 | h5
          · have e1 := lb_below (F1_le (by linarith) h5) (by norm_num : (91/64:ℝ)^6/((91/64:ℝ)^6+1) ≤ (1937/1997:ℝ))
            have e2 := lb_above (F2_le (by norm_num) h4) (by norm_num : (1/5:ℝ) ≤ (45/32:ℝ)/((45/32:ℝ)+1))
            have e3 := sq_nonneg (1/(1+s^4) - (1/5:ℝ))
            have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (91/64:ℝ)^6/((91/64:ℝ)^6+1))^2 + 141/961*((45/32:ℝ)/((45/32:ℝ)+1) - (1/5:ℝ))^2 + 0 := by norm_num
            linarith [e1, e2, e3, num]
          · rcases le_total s (183/128:ℝ) with h6 | h6
            · have e1 := lb_below (F1_le (by linarith) h6) (by norm_num : (183/128:ℝ)^6/((183/128:ℝ)^6+1) ≤ (1937/1997:ℝ))
              have e2 := lb_above (F2_le (by norm_num) h5) (by norm_num : (1/5:ℝ) ≤ (91/64:ℝ)/((91/64:ℝ)+1))
              have e3 := lb_below (F3_le (by norm_num) h5) (by norm_num : 1/(1+(91/64:ℝ)^4) ≤ (1/5:ℝ))
              have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (183/128:ℝ)^6/((183/128:ℝ)^6+1))^2 + 141/961*((91/64:ℝ)/((91/64:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(91/64:ℝ)^4))^2 := by norm_num
              linarith [e1, e2, e3, num]
            · rcases le_total s (23/16:ℝ) with h7 | h7
              · have e1 := lb_below (F1_le (by linarith) h7) (by norm_num : (23/16:ℝ)^6/((23/16:ℝ)^6+1) ≤ (1937/1997:ℝ))
                have e2 := lb_above (F2_le (by norm_num) h6) (by norm_num : (1/5:ℝ) ≤ (183/128:ℝ)/((183/128:ℝ)+1))
                have e3 := lb_below (F3_le (by norm_num) h6) (by norm_num : 1/(1+(183/128:ℝ)^4) ≤ (1/5:ℝ))
                have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (23/16:ℝ)^6/((23/16:ℝ)^6+1))^2 + 141/961*((183/128:ℝ)/((183/128:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(183/128:ℝ)^4))^2 := by norm_num
                linarith [e1, e2, e3, num]
              · rcases le_total s (185/128:ℝ) with h8 | h8
                · have e1 := lb_below (F1_le (by linarith) h8) (by norm_num : (185/128:ℝ)^6/((185/128:ℝ)^6+1) ≤ (1937/1997:ℝ))
                  have e2 := lb_above (F2_le (by norm_num) h7) (by norm_num : (1/5:ℝ) ≤ (23/16:ℝ)/((23/16:ℝ)+1))
                  have e3 := lb_below (F3_le (by norm_num) h7) (by norm_num : 1/(1+(23/16:ℝ)^4) ≤ (1/5:ℝ))
                  have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (185/128:ℝ)^6/((185/128:ℝ)^6+1))^2 + 141/961*((23/16:ℝ)/((23/16:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(23/16:ℝ)^4))^2 := by norm_num
                  linarith [e1, e2, e3, num]
                · rcases le_total s (371/256:ℝ) with h9 | h9
                  · have e1 := lb_below (F1_le (by linarith) h9) (by norm_num : (371/256:ℝ)^6/((371/256:ℝ)^6+1) ≤ (1937/1997:ℝ))
                    have e2 := lb_above (F2_le (by norm_num) h8) (by norm_num : (1/5:ℝ) ≤ (185/128:ℝ)/((185/128:ℝ)+1))
                    have e3 := lb_below (F3_le (by norm_num) h8) (by norm_num : 1/(1+(185/128:ℝ)^4) ≤ (1/5:ℝ))
                    have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (371/256:ℝ)^6/((371/256:ℝ)^6+1))^2 + 141/961*((185/128:ℝ)/((185/128:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(185/128:ℝ)^4))^2 := by norm_num
                    linarith [e1, e2, e3, num]
                  · rcases le_total s (93/64:ℝ) with h10 | h10
                    · have e1 := lb_below (F1_le (by linarith) h10) (by norm_num : (93/64:ℝ)^6/((93/64:ℝ)^6+1) ≤ (1937/1997:ℝ))
                      have e2 := lb_above (F2_le (by norm_num) h9) (by norm_num : (1/5:ℝ) ≤ (371/256:ℝ)/((371/256:ℝ)+1))
                      have e3 := lb_below (F3_le (by norm_num) h9) (by norm_num : 1/(1+(371/256:ℝ)^4) ≤ (1/5:ℝ))
                      have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (93/64:ℝ)^6/((93/64:ℝ)^6+1))^2 + 141/961*((371/256:ℝ)/((371/256:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(371/256:ℝ)^4))^2 := by norm_num
                      linarith [e1, e2, e3, num]
                    · rcases le_total s (373/256:ℝ) with h11 | h11
                      · have e1 := lb_below (F1_le (by linarith) h11) (by norm_num : (373/256:ℝ)^6/((373/256:ℝ)^6+1) ≤ (1937/1997:ℝ))
                        have e2 := lb_above (F2_le (by norm_num) h10) (by norm_num : (1/5:ℝ) ≤ (93/64:ℝ)/((93/64:ℝ)+1))
                        have e3 := lb_below (F3_le (by norm_num) h10) (by norm_num : 1/(1+(93/64:ℝ)^4) ≤ (1/5:ℝ))
                        have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (373/256:ℝ)^6/((373/256:ℝ)^6+1))^2 + 141/961*((93/64:ℝ)/((93/64:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(93/64:ℝ)^4))^2 := by norm_num
                        linarith [e1, e2, e3, num]
                      · rcases le_total s (747/512:ℝ) with h12 | h12
                        · have e1 := lb_below (F1_le (by linarith) h12) (by norm_num : (747/512:ℝ)^6/((747/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                          have e2 := lb_above (F2_le (by norm_num) h11) (by norm_num : (1/5:ℝ) ≤ (373/256:ℝ)/((373/256:ℝ)+1))
                          have e3 := lb_below (F3_le (by norm_num) h11) (by norm_num : 1/(1+(373/256:ℝ)^4) ≤ (1/5:ℝ))
                          have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (747/512:ℝ)^6/((747/512:ℝ)^6+1))^2 + 141/961*((373/256:ℝ)/((373/256:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(373/256:ℝ)^4))^2 := by norm_num
                          linarith [e1, e2, e3, num]
                        · rcases le_total s (187/128:ℝ) with h13 | h13
                          · have e1 := lb_below (F1_le (by linarith) h13) (by norm_num : (187/128:ℝ)^6/((187/128:ℝ)^6+1) ≤ (1937/1997:ℝ))
                            have e2 := lb_above (F2_le (by norm_num) h12) (by norm_num : (1/5:ℝ) ≤ (747/512:ℝ)/((747/512:ℝ)+1))
                            have e3 := lb_below (F3_le (by norm_num) h12) (by norm_num : 1/(1+(747/512:ℝ)^4) ≤ (1/5:ℝ))
                            have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (187/128:ℝ)^6/((187/128:ℝ)^6+1))^2 + 141/961*((747/512:ℝ)/((747/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(747/512:ℝ)^4))^2 := by norm_num
                            linarith [e1, e2, e3, num]
                          · rcases le_total s (749/512:ℝ) with h14 | h14
                            · have e1 := lb_below (F1_le (by linarith) h14) (by norm_num : (749/512:ℝ)^6/((749/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                              have e2 := lb_above (F2_le (by norm_num) h13) (by norm_num : (1/5:ℝ) ≤ (187/128:ℝ)/((187/128:ℝ)+1))
                              have e3 := lb_below (F3_le (by norm_num) h13) (by norm_num : 1/(1+(187/128:ℝ)^4) ≤ (1/5:ℝ))
                              have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (749/512:ℝ)^6/((749/512:ℝ)^6+1))^2 + 141/961*((187/128:ℝ)/((187/128:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(187/128:ℝ)^4))^2 := by norm_num
                              linarith [e1, e2, e3, num]
                            · rcases le_total s (375/256:ℝ) with h15 | h15
                              · have e1 := lb_below (F1_le (by linarith) h15) (by norm_num : (375/256:ℝ)^6/((375/256:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                have e2 := lb_above (F2_le (by norm_num) h14) (by norm_num : (1/5:ℝ) ≤ (749/512:ℝ)/((749/512:ℝ)+1))
                                have e3 := lb_below (F3_le (by norm_num) h14) (by norm_num : 1/(1+(749/512:ℝ)^4) ≤ (1/5:ℝ))
                                have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (375/256:ℝ)^6/((375/256:ℝ)^6+1))^2 + 141/961*((749/512:ℝ)/((749/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(749/512:ℝ)^4))^2 := by norm_num
                                linarith [e1, e2, e3, num]
                              · rcases le_total s (751/512:ℝ) with h16 | h16
                                · have e1 := lb_below (F1_le (by linarith) h16) (by norm_num : (751/512:ℝ)^6/((751/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                  have e2 := lb_above (F2_le (by norm_num) h15) (by norm_num : (1/5:ℝ) ≤ (375/256:ℝ)/((375/256:ℝ)+1))
                                  have e3 := lb_below (F3_le (by norm_num) h15) (by norm_num : 1/(1+(375/256:ℝ)^4) ≤ (1/5:ℝ))
                                  have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (751/512:ℝ)^6/((751/512:ℝ)^6+1))^2 + 141/961*((375/256:ℝ)/((375/256:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(375/256:ℝ)^4))^2 := by norm_num
                                  linarith [e1, e2, e3, num]
                                · rcases le_total s (1503/1024:ℝ) with h17 | h17
                                  · have e1 := lb_below (F1_le (by linarith) h17) (by norm_num : (1503/1024:ℝ)^6/((1503/1024:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                    have e2 := lb_above (F2_le (by norm_num) h16) (by norm_num : (1/5:ℝ) ≤ (751/512:ℝ)/((751/512:ℝ)+1))
                                    have e3 := lb_below (F3_le (by norm_num) h16) (by norm_num : 1/(1+(751/512:ℝ)^4) ≤ (1/5:ℝ))
                                    have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (1503/1024:ℝ)^6/((1503/1024:ℝ)^6+1))^2 + 141/961*((751/512:ℝ)/((751/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(751/512:ℝ)^4))^2 := by norm_num
                                    linarith [e1, e2, e3, num]
                                  · rcases le_total s (47/32:ℝ) with h18 | h18
                                    · have e1 := lb_below (F1_le (by linarith) h18) (by norm_num : (47/32:ℝ)^6/((47/32:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                      have e2 := lb_above (F2_le (by norm_num) h17) (by norm_num : (1/5:ℝ) ≤ (1503/1024:ℝ)/((1503/1024:ℝ)+1))
                                      have e3 := lb_below (F3_le (by norm_num) h17) (by norm_num : 1/(1+(1503/1024:ℝ)^4) ≤ (1/5:ℝ))
                                      have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (47/32:ℝ)^6/((47/32:ℝ)^6+1))^2 + 141/961*((1503/1024:ℝ)/((1503/1024:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(1503/1024:ℝ)^4))^2 := by norm_num
                                      linarith [e1, e2, e3, num]
                                    · rcases le_total s (1505/1024:ℝ) with h19 | h19
                                      · have e1 := lb_below (F1_le (by linarith) h19) (by norm_num : (1505/1024:ℝ)^6/((1505/1024:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                        have e2 := lb_above (F2_le (by norm_num) h18) (by norm_num : (1/5:ℝ) ≤ (47/32:ℝ)/((47/32:ℝ)+1))
                                        have e3 := lb_below (F3_le (by norm_num) h18) (by norm_num : 1/(1+(47/32:ℝ)^4) ≤ (1/5:ℝ))
                                        have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (1505/1024:ℝ)^6/((1505/1024:ℝ)^6+1))^2 + 141/961*((47/32:ℝ)/((47/32:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(47/32:ℝ)^4))^2 := by norm_num
                                        linarith [e1, e2, e3, num]
                                      · rcases le_total s (753/512:ℝ) with h20 | h20
                                        · have e1 := lb_below (F1_le (by linarith) h20) (by norm_num : (753/512:ℝ)^6/((753/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                          have e2 := lb_above (F2_le (by norm_num) h19) (by norm_num : (1/5:ℝ) ≤ (1505/1024:ℝ)/((1505/1024:ℝ)+1))
                                          have e3 := lb_below (F3_le (by norm_num) h19) (by norm_num : 1/(1+(1505/1024:ℝ)^4) ≤ (1/5:ℝ))
                                          have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (753/512:ℝ)^6/((753/512:ℝ)^6+1))^2 + 141/961*((1505/1024:ℝ)/((1505/1024:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(1505/1024:ℝ)^4))^2 := by norm_num
                                          linarith [e1, e2, e3, num]
                                        · rcases le_total s (1507/1024:ℝ) with h21 | h21
                                          · have e1 := lb_below (F1_le (by linarith) h21) (by norm_num : (1507/1024:ℝ)^6/((1507/1024:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                            have e2 := lb_above (F2_le (by norm_num) h20) (by norm_num : (1/5:ℝ) ≤ (753/512:ℝ)/((753/512:ℝ)+1))
                                            have e3 := lb_below (F3_le (by norm_num) h20) (by norm_num : 1/(1+(753/512:ℝ)^4) ≤ (1/5:ℝ))
                                            have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (1507/1024:ℝ)^6/((1507/1024:ℝ)^6+1))^2 + 141/961*((753/512:ℝ)/((753/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(753/512:ℝ)^4))^2 := by norm_num
                                            linarith [e1, e2, e3, num]
                                          · rcases le_total s (377/256:ℝ) with h22 | h22
                                            · have e1 := lb_below (F1_le (by linarith) h22) (by norm_num : (377/256:ℝ)^6/((377/256:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                              have e2 := lb_above (F2_le (by norm_num) h21) (by norm_num : (1/5:ℝ) ≤ (1507/1024:ℝ)/((1507/1024:ℝ)+1))
                                              have e3 := lb_below (F3_le (by norm_num) h21) (by norm_num : 1/(1+(1507/1024:ℝ)^4) ≤ (1/5:ℝ))
                                              have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (377/256:ℝ)^6/((377/256:ℝ)^6+1))^2 + 141/961*((1507/1024:ℝ)/((1507/1024:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(1507/1024:ℝ)^4))^2 := by norm_num
                                              linarith [e1, e2, e3, num]
                                            · rcases le_total s (1509/1024:ℝ) with h23 | h23
                                              · have e1 := lb_below (F1_le (by linarith) h23) (by norm_num : (1509/1024:ℝ)^6/((1509/1024:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                have e2 := lb_above (F2_le (by norm_num) h22) (by norm_num : (1/5:ℝ) ≤ (377/256:ℝ)/((377/256:ℝ)+1))
                                                have e3 := lb_below (F3_le (by norm_num) h22) (by norm_num : 1/(1+(377/256:ℝ)^4) ≤ (1/5:ℝ))
                                                have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (1509/1024:ℝ)^6/((1509/1024:ℝ)^6+1))^2 + 141/961*((377/256:ℝ)/((377/256:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(377/256:ℝ)^4))^2 := by norm_num
                                                linarith [e1, e2, e3, num]
                                              · rcases le_total s (755/512:ℝ) with h24 | h24
                                                · have e1 := lb_below (F1_le (by linarith) h24) (by norm_num : (755/512:ℝ)^6/((755/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                  have e2 := lb_above (F2_le (by norm_num) h23) (by norm_num : (1/5:ℝ) ≤ (1509/1024:ℝ)/((1509/1024:ℝ)+1))
                                                  have e3 := lb_below (F3_le (by norm_num) h23) (by norm_num : 1/(1+(1509/1024:ℝ)^4) ≤ (1/5:ℝ))
                                                  have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (755/512:ℝ)^6/((755/512:ℝ)^6+1))^2 + 141/961*((1509/1024:ℝ)/((1509/1024:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(1509/1024:ℝ)^4))^2 := by norm_num
                                                  linarith [e1, e2, e3, num]
                                                · rcases le_total s (1511/1024:ℝ) with h25 | h25
                                                  · have e1 := lb_below (F1_le (by linarith) h25) (by norm_num : (1511/1024:ℝ)^6/((1511/1024:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                    have e2 := lb_above (F2_le (by norm_num) h24) (by norm_num : (1/5:ℝ) ≤ (755/512:ℝ)/((755/512:ℝ)+1))
                                                    have e3 := lb_below (F3_le (by norm_num) h24) (by norm_num : 1/(1+(755/512:ℝ)^4) ≤ (1/5:ℝ))
                                                    have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (1511/1024:ℝ)^6/((1511/1024:ℝ)^6+1))^2 + 141/961*((755/512:ℝ)/((755/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(755/512:ℝ)^4))^2 := by norm_num
                                                    linarith [e1, e2, e3, num]
                                                  · rcases le_total s (189/128:ℝ) with h26 | h26
                                                    · have e1 := lb_below (F1_le (by linarith) h26) (by norm_num : (189/128:ℝ)^6/((189/128:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                      have e2 := lb_above (F2_le (by norm_num) h25) (by norm_num : (1/5:ℝ) ≤ (1511/1024:ℝ)/((1511/1024:ℝ)+1))
                                                      have e3 := lb_below (F3_le (by norm_num) h25) (by norm_num : 1/(1+(1511/1024:ℝ)^4) ≤ (1/5:ℝ))
                                                      have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (189/128:ℝ)^6/((189/128:ℝ)^6+1))^2 + 141/961*((1511/1024:ℝ)/((1511/1024:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(1511/1024:ℝ)^4))^2 := by norm_num
                                                      linarith [e1, e2, e3, num]
                                                    · rcases le_total s (1513/1024:ℝ) with h27 | h27
                                                      · have e1 := lb_below (F1_le (by linarith) h27) (by norm_num : (1513/1024:ℝ)^6/((1513/1024:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                        have e2 := lb_above (F2_le (by norm_num) h26) (by norm_num : (1/5:ℝ) ≤ (189/128:ℝ)/((189/128:ℝ)+1))
                                                        have e3 := lb_below (F3_le (by norm_num) h26) (by norm_num : 1/(1+(189/128:ℝ)^4) ≤ (1/5:ℝ))
                                                        have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (1513/1024:ℝ)^6/((1513/1024:ℝ)^6+1))^2 + 141/961*((189/128:ℝ)/((189/128:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(189/128:ℝ)^4))^2 := by norm_num
                                                        linarith [e1, e2, e3, num]
                                                      · rcases le_total s (757/512:ℝ) with h28 | h28
                                                        · have e1 := lb_below (F1_le (by linarith) h28) (by norm_num : (757/512:ℝ)^6/((757/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                          have e2 := lb_above (F2_le (by norm_num) h27) (by norm_num : (1/5:ℝ) ≤ (1513/1024:ℝ)/((1513/1024:ℝ)+1))
                                                          have e3 := lb_below (F3_le (by norm_num) h27) (by norm_num : 1/(1+(1513/1024:ℝ)^4) ≤ (1/5:ℝ))
                                                          have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (757/512:ℝ)^6/((757/512:ℝ)^6+1))^2 + 141/961*((1513/1024:ℝ)/((1513/1024:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(1513/1024:ℝ)^4))^2 := by norm_num
                                                          linarith [e1, e2, e3, num]
                                                        · rcases le_total s (1515/1024:ℝ) with h29 | h29
                                                          · have e1 := lb_below (F1_le (by linarith) h29) (by norm_num : (1515/1024:ℝ)^6/((1515/1024:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                            have e2 := lb_above (F2_le (by norm_num) h28) (by norm_num : (1/5:ℝ) ≤ (757/512:ℝ)/((757/512:ℝ)+1))
                                                            have e3 := lb_below (F3_le (by norm_num) h28) (by norm_num : 1/(1+(757/512:ℝ)^4) ≤ (1/5:ℝ))
                                                            have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (1515/1024:ℝ)^6/((1515/1024:ℝ)^6+1))^2 + 141/961*((757/512:ℝ)/((757/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(757/512:ℝ)^4))^2 := by norm_num
                                                            linarith [e1, e2, e3, num]
                                                          · rcases le_total s (379/256:ℝ) with h30 | h30
                                                            · have e1 := lb_below (F1_le (by linarith) h30) (by norm_num : (379/256:ℝ)^6/((379/256:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                              have e2 := lb_above (F2_le (by norm_num) h29) (by norm_num : (1/5:ℝ) ≤ (1515/1024:ℝ)/((1515/1024:ℝ)+1))
                                                              have e3 := lb_below (F3_le (by norm_num) h29) (by norm_num : 1/(1+(1515/1024:ℝ)^4) ≤ (1/5:ℝ))
                                                              have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (379/256:ℝ)^6/((379/256:ℝ)^6+1))^2 + 141/961*((1515/1024:ℝ)/((1515/1024:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(1515/1024:ℝ)^4))^2 := by norm_num
                                                              linarith [e1, e2, e3, num]
                                                            · rcases le_total s (1517/1024:ℝ) with h31 | h31
                                                              · have e1 := lb_below (F1_le (by linarith) h31) (by norm_num : (1517/1024:ℝ)^6/((1517/1024:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                have e2 := lb_above (F2_le (by norm_num) h30) (by norm_num : (1/5:ℝ) ≤ (379/256:ℝ)/((379/256:ℝ)+1))
                                                                have e3 := lb_below (F3_le (by norm_num) h30) (by norm_num : 1/(1+(379/256:ℝ)^4) ≤ (1/5:ℝ))
                                                                have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (1517/1024:ℝ)^6/((1517/1024:ℝ)^6+1))^2 + 141/961*((379/256:ℝ)/((379/256:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(379/256:ℝ)^4))^2 := by norm_num
                                                                linarith [e1, e2, e3, num]
                                                              · rcases le_total s (759/512:ℝ) with h32 | h32
                                                                · have e1 := lb_below (F1_le (by linarith) h32) (by norm_num : (759/512:ℝ)^6/((759/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                  have e2 := lb_above (F2_le (by norm_num) h31) (by norm_num : (1/5:ℝ) ≤ (1517/1024:ℝ)/((1517/1024:ℝ)+1))
                                                                  have e3 := lb_below (F3_le (by norm_num) h31) (by norm_num : 1/(1+(1517/1024:ℝ)^4) ≤ (1/5:ℝ))
                                                                  have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (759/512:ℝ)^6/((759/512:ℝ)^6+1))^2 + 141/961*((1517/1024:ℝ)/((1517/1024:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(1517/1024:ℝ)^4))^2 := by norm_num
                                                                  linarith [e1, e2, e3, num]
                                                                · rcases le_total s (1519/1024:ℝ) with h33 | h33
                                                                  · have e1 := lb_below (F1_le (by linarith) h33) (by norm_num : (1519/1024:ℝ)^6/((1519/1024:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                    have e2 := lb_above (F2_le (by norm_num) h32) (by norm_num : (1/5:ℝ) ≤ (759/512:ℝ)/((759/512:ℝ)+1))
                                                                    have e3 := lb_below (F3_le (by norm_num) h32) (by norm_num : 1/(1+(759/512:ℝ)^4) ≤ (1/5:ℝ))
                                                                    have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (1519/1024:ℝ)^6/((1519/1024:ℝ)^6+1))^2 + 141/961*((759/512:ℝ)/((759/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(759/512:ℝ)^4))^2 := by norm_num
                                                                    linarith [e1, e2, e3, num]
                                                                  · rcases le_total s (95/64:ℝ) with h34 | h34
                                                                    · have e1 := lb_below (F1_le (by linarith) h34) (by norm_num : (95/64:ℝ)^6/((95/64:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                      have e2 := lb_above (F2_le (by norm_num) h33) (by norm_num : (1/5:ℝ) ≤ (1519/1024:ℝ)/((1519/1024:ℝ)+1))
                                                                      have e3 := lb_below (F3_le (by norm_num) h33) (by norm_num : 1/(1+(1519/1024:ℝ)^4) ≤ (1/5:ℝ))
                                                                      have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (95/64:ℝ)^6/((95/64:ℝ)^6+1))^2 + 141/961*((1519/1024:ℝ)/((1519/1024:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(1519/1024:ℝ)^4))^2 := by norm_num
                                                                      linarith [e1, e2, e3, num]
                                                                    · rcases le_total s (761/512:ℝ) with h35 | h35
                                                                      · have e1 := lb_below (F1_le (by linarith) h35) (by norm_num : (761/512:ℝ)^6/((761/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                        have e2 := lb_above (F2_le (by norm_num) h34) (by norm_num : (1/5:ℝ) ≤ (95/64:ℝ)/((95/64:ℝ)+1))
                                                                        have e3 := lb_below (F3_le (by norm_num) h34) (by norm_num : 1/(1+(95/64:ℝ)^4) ≤ (1/5:ℝ))
                                                                        have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (761/512:ℝ)^6/((761/512:ℝ)^6+1))^2 + 141/961*((95/64:ℝ)/((95/64:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(95/64:ℝ)^4))^2 := by norm_num
                                                                        linarith [e1, e2, e3, num]
                                                                      · rcases le_total s (381/256:ℝ) with h36 | h36
                                                                        · have e1 := lb_below (F1_le (by linarith) h36) (by norm_num : (381/256:ℝ)^6/((381/256:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                          have e2 := lb_above (F2_le (by norm_num) h35) (by norm_num : (1/5:ℝ) ≤ (761/512:ℝ)/((761/512:ℝ)+1))
                                                                          have e3 := lb_below (F3_le (by norm_num) h35) (by norm_num : 1/(1+(761/512:ℝ)^4) ≤ (1/5:ℝ))
                                                                          have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (381/256:ℝ)^6/((381/256:ℝ)^6+1))^2 + 141/961*((761/512:ℝ)/((761/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(761/512:ℝ)^4))^2 := by norm_num
                                                                          linarith [e1, e2, e3, num]
                                                                        · rcases le_total s (763/512:ℝ) with h37 | h37
                                                                          · have e1 := lb_below (F1_le (by linarith) h37) (by norm_num : (763/512:ℝ)^6/((763/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                            have e2 := lb_above (F2_le (by norm_num) h36) (by norm_num : (1/5:ℝ) ≤ (381/256:ℝ)/((381/256:ℝ)+1))
                                                                            have e3 := lb_below (F3_le (by norm_num) h36) (by norm_num : 1/(1+(381/256:ℝ)^4) ≤ (1/5:ℝ))
                                                                            have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (763/512:ℝ)^6/((763/512:ℝ)^6+1))^2 + 141/961*((381/256:ℝ)/((381/256:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(381/256:ℝ)^4))^2 := by norm_num
                                                                            linarith [e1, e2, e3, num]
                                                                          · rcases le_total s (191/128:ℝ) with h38 | h38
                                                                            · have e1 := lb_below (F1_le (by linarith) h38) (by norm_num : (191/128:ℝ)^6/((191/128:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                              have e2 := lb_above (F2_le (by norm_num) h37) (by norm_num : (1/5:ℝ) ≤ (763/512:ℝ)/((763/512:ℝ)+1))
                                                                              have e3 := lb_below (F3_le (by norm_num) h37) (by norm_num : 1/(1+(763/512:ℝ)^4) ≤ (1/5:ℝ))
                                                                              have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (191/128:ℝ)^6/((191/128:ℝ)^6+1))^2 + 141/961*((763/512:ℝ)/((763/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(763/512:ℝ)^4))^2 := by norm_num
                                                                              linarith [e1, e2, e3, num]
                                                                            · rcases le_total s (765/512:ℝ) with h39 | h39
                                                                              · have e1 := lb_below (F1_le (by linarith) h39) (by norm_num : (765/512:ℝ)^6/((765/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                                have e2 := lb_above (F2_le (by norm_num) h38) (by norm_num : (1/5:ℝ) ≤ (191/128:ℝ)/((191/128:ℝ)+1))
                                                                                have e3 := lb_below (F3_le (by norm_num) h38) (by norm_num : 1/(1+(191/128:ℝ)^4) ≤ (1/5:ℝ))
                                                                                have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (765/512:ℝ)^6/((765/512:ℝ)^6+1))^2 + 141/961*((191/128:ℝ)/((191/128:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(191/128:ℝ)^4))^2 := by norm_num
                                                                                linarith [e1, e2, e3, num]
                                                                              · rcases le_total s (767/512:ℝ) with h40 | h40
                                                                                · have e1 := lb_below (F1_le (by linarith) h40) (by norm_num : (767/512:ℝ)^6/((767/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                                  have e2 := lb_above (F2_le (by norm_num) h39) (by norm_num : (1/5:ℝ) ≤ (765/512:ℝ)/((765/512:ℝ)+1))
                                                                                  have e3 := lb_below (F3_le (by norm_num) h39) (by norm_num : 1/(1+(765/512:ℝ)^4) ≤ (1/5:ℝ))
                                                                                  have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (767/512:ℝ)^6/((767/512:ℝ)^6+1))^2 + 141/961*((765/512:ℝ)/((765/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(765/512:ℝ)^4))^2 := by norm_num
                                                                                  linarith [e1, e2, e3, num]
                                                                                · rcases le_total s (769/512:ℝ) with h41 | h41
                                                                                  · have e1 := lb_below (F1_le (by linarith) h41) (by norm_num : (769/512:ℝ)^6/((769/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                                    have e2 := lb_above (F2_le (by norm_num) h40) (by norm_num : (1/5:ℝ) ≤ (767/512:ℝ)/((767/512:ℝ)+1))
                                                                                    have e3 := lb_below (F3_le (by norm_num) h40) (by norm_num : 1/(1+(767/512:ℝ)^4) ≤ (1/5:ℝ))
                                                                                    have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (769/512:ℝ)^6/((769/512:ℝ)^6+1))^2 + 141/961*((767/512:ℝ)/((767/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(767/512:ℝ)^4))^2 := by norm_num
                                                                                    linarith [e1, e2, e3, num]
                                                                                  · rcases le_total s (771/512:ℝ) with h42 | h42
                                                                                    · have e1 := lb_below (F1_le (by linarith) h42) (by norm_num : (771/512:ℝ)^6/((771/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                                      have e2 := lb_above (F2_le (by norm_num) h41) (by norm_num : (1/5:ℝ) ≤ (769/512:ℝ)/((769/512:ℝ)+1))
                                                                                      have e3 := lb_below (F3_le (by norm_num) h41) (by norm_num : 1/(1+(769/512:ℝ)^4) ≤ (1/5:ℝ))
                                                                                      have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (771/512:ℝ)^6/((771/512:ℝ)^6+1))^2 + 141/961*((769/512:ℝ)/((769/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(769/512:ℝ)^4))^2 := by norm_num
                                                                                      linarith [e1, e2, e3, num]
                                                                                    · rcases le_total s (775/512:ℝ) with h43 | h43
                                                                                      · have e1 := lb_below (F1_le (by linarith) h43) (by norm_num : (775/512:ℝ)^6/((775/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                                        have e2 := lb_above (F2_le (by norm_num) h42) (by norm_num : (1/5:ℝ) ≤ (771/512:ℝ)/((771/512:ℝ)+1))
                                                                                        have e3 := lb_below (F3_le (by norm_num) h42) (by norm_num : 1/(1+(771/512:ℝ)^4) ≤ (1/5:ℝ))
                                                                                        have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (775/512:ℝ)^6/((775/512:ℝ)^6+1))^2 + 141/961*((771/512:ℝ)/((771/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(771/512:ℝ)^4))^2 := by norm_num
                                                                                        linarith [e1, e2, e3, num]
                                                                                      · rcases le_total s (779/512:ℝ) with h44 | h44
                                                                                        · have e1 := lb_below (F1_le (by linarith) h44) (by norm_num : (779/512:ℝ)^6/((779/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                                          have e2 := lb_above (F2_le (by norm_num) h43) (by norm_num : (1/5:ℝ) ≤ (775/512:ℝ)/((775/512:ℝ)+1))
                                                                                          have e3 := lb_below (F3_le (by norm_num) h43) (by norm_num : 1/(1+(775/512:ℝ)^4) ≤ (1/5:ℝ))
                                                                                          have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (779/512:ℝ)^6/((779/512:ℝ)^6+1))^2 + 141/961*((775/512:ℝ)/((775/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(775/512:ℝ)^4))^2 := by norm_num
                                                                                          linarith [e1, e2, e3, num]
                                                                                        · rcases le_total s (787/512:ℝ) with h45 | h45
                                                                                          · have e1 := lb_below (F1_le (by linarith) h45) (by norm_num : (787/512:ℝ)^6/((787/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                                            have e2 := lb_above (F2_le (by norm_num) h44) (by norm_num : (1/5:ℝ) ≤ (779/512:ℝ)/((779/512:ℝ)+1))
                                                                                            have e3 := lb_below (F3_le (by norm_num) h44) (by norm_num : 1/(1+(779/512:ℝ)^4) ≤ (1/5:ℝ))
                                                                                            have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (787/512:ℝ)^6/((787/512:ℝ)^6+1))^2 + 141/961*((779/512:ℝ)/((779/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(779/512:ℝ)^4))^2 := by norm_num
                                                                                            linarith [e1, e2, e3, num]
                                                                                          · rcases le_total s (803/512:ℝ) with h46 | h46
                                                                                            · have e1 := lb_below (F1_le (by linarith) h46) (by norm_num : (803/512:ℝ)^6/((803/512:ℝ)^6+1) ≤ (1937/1997:ℝ))
                                                                                              have e2 := lb_above (F2_le (by norm_num) h45) (by norm_num : (1/5:ℝ) ≤ (787/512:ℝ)/((787/512:ℝ)+1))
                                                                                              have e3 := lb_below (F3_le (by norm_num) h45) (by norm_num : 1/(1+(787/512:ℝ)^4) ≤ (1/5:ℝ))
                                                                                              have num : (101/4000:ℝ) ≤ 5991/9610*((1937/1997:ℝ) - (803/512:ℝ)^6/((803/512:ℝ)^6+1))^2 + 141/961*((787/512:ℝ)/((787/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(787/512:ℝ)^4))^2 := by norm_num
                                                                                              linarith [e1, e2, e3, num]
                                                                                            · have e1 := sq_nonneg (s^6/(s^6+1) - (1937/1997:ℝ))
                                                                                              have e2 := lb_above (F2_le (by norm_num) h46) (by norm_num : (1/5:ℝ) ≤ (803/512:ℝ)/((803/512:ℝ)+1))
                                                                                              have e3 := lb_below (F3_le (by norm_num) h46) (by norm_num : 1/(1+(803/512:ℝ)^4) ≤ (1/5:ℝ))
                                                                                              have num : (101/4000:ℝ) ≤ 0 + 141/961*((803/512:ℝ)/((803/512:ℝ)+1) - (1/5:ℝ))^2 + 2209/9610*((1/5:ℝ) - 1/(1+(803/512:ℝ)^4))^2 := by norm_num
                                                                                              linarith [e1, e2, e3, num]

theorem binRegret_fAlpha_family_ge (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    (101/4000:ℝ) ≤ binRegret (fAlpha α) (1/5) 1 (3/5) (15/62) 1 (15/62) 1 := by
  rw [binRegret_fam]
  have hs1 : 1 ≤ (2:ℝ) ^ α := Real.one_le_rpow (by norm_num) hα.1
  have hs2 : (2:ℝ) ^ α ≤ 2 := by
    calc (2:ℝ) ^ α ≤ (2:ℝ) ^ (1:ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hα.2
      _ = 2 := Real.rpow_one 2
  exact G_ge _ hs1 hs2

theorem RegCI_fAlpha_family_ge :
    (((101/4000 : ℝ)) : EReal) ≤ ⨅ α ∈ Set.Icc (0:ℝ) 1, RegCI.{u} (fAlpha α) := by
  refine le_iInf₂ fun α hα => ?_
  have h := binRegret_le_Reg_two.{u} (fAlpha α) (1/5) 1 (by norm_num [IsStatePair]) (3/5) (15/62) 1
    (15/62) 1 (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (EReal.coe_le_coe_iff.mpr (binRegret_fAlpha_family_ge α hα)) (le_trans h ?_)
  unfold RegCI Reg
  exact iSup₂_le fun I hI => le_iSup₂ (f := fun (J : Instance.{u}) (_ : J.IsCI) =>
    ((regret (fAlpha α) J : ℝ) : EReal)) I hI.1

end PriorAgnosticAgg

open PriorAgnosticAgg in
theorem solution (α : ℝ) (hα : α ∈ Set.Icc (0:ℝ) 1) :
    (101/4000:ℝ) ≤ binRegret (fAlpha α) (1/5) 1 (3/5) (15/62) 1 (15/62) 1 :=
  PriorAgnosticAgg.binRegret_fAlpha_family_ge α hα
