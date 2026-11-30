-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p021
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T01:40:08.120167+00:00
-- url     : https://prove2.me/submissions/46a18992-c71f-4404-81b7-020476f96812

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Theorems.hex_52.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_chart_weaken_parameters
import Theorems.hex_4b.hex_7d.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b000
import Theorems.hex_21.hex_ad.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b001
import Theorems.hex_13.hex_70.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b002
import Theorems.hex_ff.hex_f2.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b003
import Theorems.hex_a5.hex_b1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b004
import Theorems.hex_1f.hex_11.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b005
import Theorems.hex_05.hex_4a.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b006
import Theorems.hex_b5.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b007
import Theorems.hex_7f.hex_04.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b008
import Theorems.hex_aa.hex_2f.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b009
import Theorems.hex_f0.hex_c4.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b010
import Theorems.hex_dc.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b011
import Theorems.hex_e9.hex_05.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b012
import Theorems.hex_f7.hex_0d.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b013
import Theorems.hex_03.hex_b9.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b014
import Theorems.hex_55.hex_67.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b015
import Theorems.hex_ba.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b016
import Theorems.hex_63.hex_38.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b017
import Theorems.hex_b6.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b018
import Theorems.hex_8e.hex_fc.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b019
import Theorems.hex_44.hex_5d.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b020
import Theorems.hex_6e.hex_3e.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b021
import Theorems.hex_91.hex_7c.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b022
import Theorems.hex_72.hex_da.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b023
import Theorems.hex_54.hex_60.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b024
import Theorems.hex_8d.hex_97.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b025
import Theorems.hex_6d.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b026
import Theorems.hex_9f.hex_03.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b027
import Theorems.hex_43.hex_52.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b028
import Theorems.hex_49.hex_d5.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p020_b029
import Theorems.hex_0f.hex_4d.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p021_b030
import Theorems.hex_df.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b031
import Theorems.hex_64.hex_97.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b032
import Theorems.hex_a1.hex_08.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b033
import Theorems.hex_d4.hex_3a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b034
import Theorems.hex_a4.hex_d0.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b035
import Theorems.hex_4c.hex_33.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b036
import Theorems.hex_d1.hex_78.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b037
import Theorems.hex_00.hex_29.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b038
import Theorems.hex_d8.hex_39.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b039
import Theorems.hex_0e.hex_55.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b040
import Theorems.hex_2f.hex_8f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b041
import Theorems.hex_92.hex_f7.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b042
import Theorems.hex_f1.hex_c0.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b043
import Theorems.hex_4d.hex_f4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b044
import Theorems.hex_0b.hex_44.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b045
import Theorems.hex_cc.hex_3a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_b046
import Theorems.hex_7c.hex_10.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_positive63
import Theorems.hex_29.hex_36.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p021_positive87
import Theorems.hex_1c.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive_of_cases
import Theorems.hex_90.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio_of_cases
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p021 (p : ℝ) (hpa : (81/16 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) :
    (∀ X orders signs, OrderedChart p (11897/6250 : ℝ) (168549/100000 : ℝ) (80491/100000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (11897/6250 : ℝ) (168549/100000 : ℝ) (80491/100000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  have hex : ∀ c : Fin 88, c ≠ 63 → c ≠ 87 → ∀ X, OrderedChart p (11897/6250 : ℝ) (168549/100000 : ℝ) (80491/100000 : ℝ) X (distinctOrders c) (distinctSigns c) → False := by
    intro c hn63 hn87 X hX
    by_cases hb0 : c.val < 3
    · exact wide_coarse_distinct_p020_b000 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb1 : c.val < 6
    · exact wide_coarse_distinct_p021_b001 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb2 : c.val < 8
    · exact coarse_distinct_p021_b002 p hpa hpb c (by omega) hb2 hn63 hn87 X hX
    by_cases hb3 : c.val < 10
    · exact coarse_distinct_p021_b003 p hpa hpb c (by omega) hb3 hn63 hn87 X hX
    by_cases hb4 : c.val < 13
    · exact wide_coarse_distinct_p021_b004 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb5 : c.val < 15
    · exact wide_coarse_distinct_p020_b005 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb6 : c.val < 17
    · exact wide_coarse_distinct_p021_b006 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb7 : c.val < 19
    · exact wide_coarse_distinct_p021_b007 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb8 : c.val < 21
    · exact wide_coarse_distinct_p020_b008 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb9 : c.val < 22
    · exact wide_coarse_distinct_p020_b009 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb10 : c.val < 23
    · exact wide_coarse_distinct_p020_b010 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb11 : c.val < 25
    · exact wide_coarse_distinct_p020_b011 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb12 : c.val < 27
    · exact wide_coarse_distinct_p021_b012 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb13 : c.val < 29
    · exact wide_coarse_distinct_p020_b013 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb14 : c.val < 30
    · exact wide_coarse_distinct_p020_b014 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb15 : c.val < 31
    · exact wide_coarse_distinct_p020_b015 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb16 : c.val < 33
    · exact wide_coarse_distinct_p020_b016 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb17 : c.val < 36
    · exact wide_coarse_distinct_p020_b017 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb18 : c.val < 37
    · exact wide_coarse_distinct_p020_b018 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb19 : c.val < 38
    · exact wide_coarse_distinct_p020_b019 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb20 : c.val < 39
    · exact wide_coarse_distinct_p020_b020 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb21 : c.val < 41
    · exact wide_coarse_distinct_p020_b021 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb22 : c.val < 44
    · exact wide_coarse_distinct_p021_b022 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb23 : c.val < 45
    · exact wide_coarse_distinct_p020_b023 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb24 : c.val < 46
    · exact wide_coarse_distinct_p020_b024 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb25 : c.val < 47
    · exact wide_coarse_distinct_p020_b025 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb26 : c.val < 48
    · exact wide_coarse_distinct_p021_b026 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb27 : c.val < 49
    · exact wide_coarse_distinct_p021_b027 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb28 : c.val < 50
    · exact wide_coarse_distinct_p020_b028 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb29 : c.val < 51
    · exact wide_coarse_distinct_p020_b029 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb30 : c.val < 52
    · exact wide_coarse_distinct_p021_b030 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb31 : c.val < 56
    · exact coarse_distinct_p021_b031 p hpa hpb c (by omega) hb31 hn63 hn87 X hX
    by_cases hb32 : c.val < 57
    · exact coarse_distinct_p021_b032 p hpa hpb c (by omega) hb32 hn63 hn87 X hX
    by_cases hb33 : c.val < 58
    · exact coarse_distinct_p021_b033 p hpa hpb c (by omega) hb33 hn63 hn87 X hX
    by_cases hb34 : c.val < 59
    · exact coarse_distinct_p021_b034 p hpa hpb c (by omega) hb34 hn63 hn87 X hX
    by_cases hb35 : c.val < 60
    · exact coarse_distinct_p021_b035 p hpa hpb c (by omega) hb35 hn63 hn87 X hX
    by_cases hb36 : c.val < 65
    · exact coarse_distinct_p021_b036 p hpa hpb c (by omega) hb36 hn63 hn87 X hX
    by_cases hb37 : c.val < 68
    · exact coarse_distinct_p021_b037 p hpa hpb c (by omega) hb37 hn63 hn87 X hX
    by_cases hb38 : c.val < 70
    · exact coarse_distinct_p021_b038 p hpa hpb c (by omega) hb38 hn63 hn87 X hX
    by_cases hb39 : c.val < 72
    · exact coarse_distinct_p021_b039 p hpa hpb c (by omega) hb39 hn63 hn87 X hX
    by_cases hb40 : c.val < 75
    · exact coarse_distinct_p021_b040 p hpa hpb c (by omega) hb40 hn63 hn87 X hX
    by_cases hb41 : c.val < 76
    · exact coarse_distinct_p021_b041 p hpa hpb c (by omega) hb41 hn63 hn87 X hX
    by_cases hb42 : c.val < 78
    · exact coarse_distinct_p021_b042 p hpa hpb c (by omega) hb42 hn63 hn87 X hX
    by_cases hb43 : c.val < 80
    · exact coarse_distinct_p021_b043 p hpa hpb c (by omega) hb43 hn63 hn87 X hX
    by_cases hb44 : c.val < 82
    · exact coarse_distinct_p021_b044 p hpa hpb c (by omega) hb44 hn63 hn87 X hX
    by_cases hb45 : c.val < 85
    · exact coarse_distinct_p021_b045 p hpa hpb c (by omega) hb45 hn63 hn87 X hX
    exact coarse_distinct_p021_b046 p hpa hpb c (by omega) (by omega) hn63 hn87 X hX
  have hp : ∀ c : Fin 88, c=63 ∨ c=87 → ∀ X,
      OrderedChart p (11897/6250 : ℝ) (168549/100000 : ℝ) (80491/100000 : ℝ) X (distinctOrders c) (fun _ _ => true) →
      ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by
    intro c hc
    rcases hc with rfl|rfl
    · exact coarse_distinct_p021_positive63 p hpa hpb
    · exact coarse_distinct_p021_positive87 p hpa hpb
  exact ⟨distinct_chart_positive_of_cases p (11897/6250 : ℝ) (168549/100000 : ℝ) (80491/100000 : ℝ) hex,
    positive_chart_ratio_of_cases p (11897/6250 : ℝ) (168549/100000 : ℝ) (80491/100000 : ℝ) hp⟩

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (81/16 : ℝ) ≤ p) (hpb : p ≤ (41/8 : ℝ)) :
    (∀ X orders signs, OrderedChart p (11897/6250 : ℝ) (168549/100000 : ℝ) (80491/100000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (11897/6250 : ℝ) (168549/100000 : ℝ) (80491/100000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p021 p hpa hpb

#print axioms solution
