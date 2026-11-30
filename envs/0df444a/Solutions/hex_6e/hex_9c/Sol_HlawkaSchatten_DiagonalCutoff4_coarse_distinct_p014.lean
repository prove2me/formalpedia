-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p014
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T00:39:50.957522+00:00
-- url     : https://prove2.me/submissions/92bb72c0-3892-457f-a56b-c682f3b11e93

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Theorems.hex_52.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_chart_weaken_parameters
import Theorems.hex_1b.hex_f1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b000
import Theorems.hex_60.hex_93.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b001
import Theorems.hex_ce.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b002
import Theorems.hex_93.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b003
import Theorems.hex_55.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b004
import Theorems.hex_78.hex_eb.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p013_b005
import Theorems.hex_ed.hex_a1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b006
import Theorems.hex_94.hex_b1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p013_b007
import Theorems.hex_2d.hex_29.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p013_b008
import Theorems.hex_53.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b009
import Theorems.hex_01.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b010
import Theorems.hex_d4.hex_f2.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b011
import Theorems.hex_af.hex_03.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p013_b012
import Theorems.hex_b1.hex_4f.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b013
import Theorems.hex_30.hex_15.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b014
import Theorems.hex_a1.hex_dd.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b015
import Theorems.hex_f7.hex_73.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b016
import Theorems.hex_f4.hex_6d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b017
import Theorems.hex_fd.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b018
import Theorems.hex_1f.hex_1d.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b019
import Theorems.hex_42.hex_3f.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b020
import Theorems.hex_e6.hex_ca.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b021
import Theorems.hex_99.hex_25.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b022
import Theorems.hex_fb.hex_df.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p014_b023
import Theorems.hex_0e.hex_a8.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b024
import Theorems.hex_c4.hex_89.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b025
import Theorems.hex_83.hex_e5.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b026
import Theorems.hex_5b.hex_e7.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b027
import Theorems.hex_1b.hex_e1.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b028
import Theorems.hex_49.hex_d2.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b029
import Theorems.hex_f6.hex_df.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b030
import Theorems.hex_99.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b031
import Theorems.hex_7c.hex_8e.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b032
import Theorems.hex_1e.hex_9a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b033
import Theorems.hex_21.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b034
import Theorems.hex_10.hex_44.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_b035
import Theorems.hex_b1.hex_91.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_positive63
import Theorems.hex_81.hex_c5.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p014_positive87
import Theorems.hex_1c.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive_of_cases
import Theorems.hex_90.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio_of_cases
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p014 (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) :
    (∀ X orders signs, OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  have hex : ∀ c : Fin 88, c ≠ 63 → c ≠ 87 → ∀ X, OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X (distinctOrders c) (distinctSigns c) → False := by
    intro c hn63 hn87 X hX
    by_cases hb0 : c.val < 3
    · exact wide_coarse_distinct_p014_b000 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb1 : c.val < 5
    · exact wide_coarse_distinct_p014_b001 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb2 : c.val < 7
    · exact wide_coarse_distinct_p014_b002 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb3 : c.val < 9
    · exact wide_coarse_distinct_p014_b003 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb4 : c.val < 11
    · exact wide_coarse_distinct_p014_b004 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb5 : c.val < 13
    · exact wide_coarse_distinct_p013_b005 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb6 : c.val < 15
    · exact wide_coarse_distinct_p014_b006 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb7 : c.val < 17
    · exact wide_coarse_distinct_p013_b007 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb8 : c.val < 19
    · exact wide_coarse_distinct_p013_b008 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb9 : c.val < 21
    · exact wide_coarse_distinct_p014_b009 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb10 : c.val < 22
    · exact wide_coarse_distinct_p014_b010 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb11 : c.val < 25
    · exact wide_coarse_distinct_p014_b011 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb12 : c.val < 27
    · exact wide_coarse_distinct_p013_b012 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb13 : c.val < 29
    · exact wide_coarse_distinct_p014_b013 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb14 : c.val < 30
    · exact wide_coarse_distinct_p014_b014 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb15 : c.val < 32
    · exact coarse_distinct_p014_b015 p hpa hpb c (by omega) hb15 hn63 hn87 X hX
    by_cases hb16 : c.val < 34
    · exact coarse_distinct_p014_b016 p hpa hpb c (by omega) hb16 hn63 hn87 X hX
    by_cases hb17 : c.val < 37
    · exact coarse_distinct_p014_b017 p hpa hpb c (by omega) hb17 hn63 hn87 X hX
    by_cases hb18 : c.val < 38
    · exact wide_coarse_distinct_p014_b018 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb19 : c.val < 39
    · exact wide_coarse_distinct_p014_b019 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb20 : c.val < 41
    · exact wide_coarse_distinct_p014_b020 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb21 : c.val < 43
    · exact coarse_distinct_p014_b021 p hpa hpb c (by omega) hb21 hn63 hn87 X hX
    by_cases hb22 : c.val < 46
    · exact wide_coarse_distinct_p014_b022 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb23 : c.val < 47
    · exact wide_coarse_distinct_p014_b023 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb24 : c.val < 55
    · exact coarse_distinct_p014_b024 p hpa hpb c (by omega) hb24 hn63 hn87 X hX
    by_cases hb25 : c.val < 63
    · exact coarse_distinct_p014_b025 p hpa hpb c (by omega) hb25 hn63 hn87 X hX
    by_cases hb26 : c.val < 66
    · exact coarse_distinct_p014_b026 p hpa hpb c (by omega) hb26 hn63 hn87 X hX
    by_cases hb27 : c.val < 68
    · exact coarse_distinct_p014_b027 p hpa hpb c (by omega) hb27 hn63 hn87 X hX
    by_cases hb28 : c.val < 70
    · exact coarse_distinct_p014_b028 p hpa hpb c (by omega) hb28 hn63 hn87 X hX
    by_cases hb29 : c.val < 72
    · exact coarse_distinct_p014_b029 p hpa hpb c (by omega) hb29 hn63 hn87 X hX
    by_cases hb30 : c.val < 76
    · exact coarse_distinct_p014_b030 p hpa hpb c (by omega) hb30 hn63 hn87 X hX
    by_cases hb31 : c.val < 78
    · exact coarse_distinct_p014_b031 p hpa hpb c (by omega) hb31 hn63 hn87 X hX
    by_cases hb32 : c.val < 81
    · exact coarse_distinct_p014_b032 p hpa hpb c (by omega) hb32 hn63 hn87 X hX
    by_cases hb33 : c.val < 82
    · exact coarse_distinct_p014_b033 p hpa hpb c (by omega) hb33 hn63 hn87 X hX
    by_cases hb34 : c.val < 85
    · exact coarse_distinct_p014_b034 p hpa hpb c (by omega) hb34 hn63 hn87 X hX
    exact coarse_distinct_p014_b035 p hpa hpb c (by omega) (by omega) hn63 hn87 X hX
  have hp : ∀ c : Fin 88, c=63 ∨ c=87 → ∀ X,
      OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X (distinctOrders c) (fun _ _ => true) →
      ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by
    intro c hc
    rcases hc with rfl|rfl
    · exact coarse_distinct_p014_positive63 p hpa hpb
    · exact coarse_distinct_p014_positive87 p hpa hpb
  exact ⟨distinct_chart_positive_of_cases p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) hex,
    positive_chart_ratio_of_cases p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) hp⟩

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (37/8 : ℝ) ≤ p) (hpb : p ≤ (75/16 : ℝ)) :
    (∀ X orders signs, OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (172069/100000 : ℝ) (87867/50000 : ℝ) (15771/20000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p014 p hpa hpb

#print axioms solution
