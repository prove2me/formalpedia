-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p019
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-29T01:28:30.46634+00:00
-- url     : https://prove2.me/submissions/c8a255f4-f813-4514-aa82-c6f3daf49d05

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Theorems.hex_52.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_chart_weaken_parameters
import Theorems.hex_e6.hex_fa.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b000
import Theorems.hex_5a.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p019_b001
import Theorems.hex_1c.hex_01.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p019_b002
import Theorems.hex_10.hex_87.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p019_b003
import Theorems.hex_1d.hex_d8.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p019_b004
import Theorems.hex_2e.hex_6a.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b005
import Theorems.hex_4c.hex_58.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p019_b006
import Theorems.hex_a1.hex_a8.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p019_b007
import Theorems.hex_a7.hex_0c.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b008
import Theorems.hex_59.hex_09.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b009
import Theorems.hex_c8.hex_d8.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b010
import Theorems.hex_52.hex_3f.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p019_b012
import Theorems.hex_7a.hex_55.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b012
import Theorems.hex_23.hex_2b.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b013
import Theorems.hex_b6.hex_1a.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b014
import Theorems.hex_8b.hex_e8.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b015
import Theorems.hex_e6.hex_45.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b016
import Theorems.hex_7a.hex_c0.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b017
import Theorems.hex_c1.hex_2f.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b018
import Theorems.hex_3e.hex_99.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b019
import Theorems.hex_da.hex_f6.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p019_b022
import Theorems.hex_02.hex_3d.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b021
import Theorems.hex_a5.hex_8f.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b022
import Theorems.hex_a1.hex_8b.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p019_b026
import Theorems.hex_ec.hex_d0.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p019_b027
import Theorems.hex_d6.hex_34.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p018_b025
import Theorems.hex_ae.hex_3b.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b030
import Theorems.hex_91.hex_e4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b031
import Theorems.hex_38.hex_21.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b032
import Theorems.hex_c4.hex_25.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b033
import Theorems.hex_75.hex_10.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b034
import Theorems.hex_f3.hex_44.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b035
import Theorems.hex_6d.hex_b7.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b036
import Theorems.hex_e1.hex_75.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b037
import Theorems.hex_99.hex_0f.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b038
import Theorems.hex_6c.hex_04.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b039
import Theorems.hex_82.hex_51.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b040
import Theorems.hex_f6.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b041
import Theorems.hex_1e.hex_1c.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b042
import Theorems.hex_e4.hex_a9.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_b043
import Theorems.hex_b5.hex_df.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_positive63
import Theorems.hex_4a.hex_71.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p019_positive87
import Theorems.hex_1c.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive_of_cases
import Theorems.hex_90.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio_of_cases
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p019 (p : ℝ) (hpa : (79/16 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) :
    (∀ X orders signs, OrderedChart p (92547/50000 : ℝ) (17037/10000 : ℝ) (1601/2000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (92547/50000 : ℝ) (17037/10000 : ℝ) (1601/2000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  have hex : ∀ c : Fin 88, c ≠ 63 → c ≠ 87 → ∀ X, OrderedChart p (92547/50000 : ℝ) (17037/10000 : ℝ) (1601/2000 : ℝ) X (distinctOrders c) (distinctSigns c) → False := by
    intro c hn63 hn87 X hX
    by_cases hb0 : c.val < 3
    · exact wide_coarse_distinct_p018_b000 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb1 : c.val < 6
    · exact wide_coarse_distinct_p019_b001 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb2 : c.val < 8
    · exact wide_coarse_distinct_p019_b002 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb3 : c.val < 10
    · exact wide_coarse_distinct_p019_b003 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb4 : c.val < 13
    · exact wide_coarse_distinct_p019_b004 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb5 : c.val < 15
    · exact wide_coarse_distinct_p018_b005 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb6 : c.val < 17
    · exact wide_coarse_distinct_p019_b006 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb7 : c.val < 19
    · exact wide_coarse_distinct_p019_b007 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb8 : c.val < 21
    · exact wide_coarse_distinct_p018_b008 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb9 : c.val < 22
    · exact wide_coarse_distinct_p018_b009 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb10 : c.val < 23
    · exact wide_coarse_distinct_p018_b010 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb11 : c.val < 25
    · exact wide_coarse_distinct_p018_b010 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb12 : c.val < 27
    · exact wide_coarse_distinct_p019_b012 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb13 : c.val < 29
    · exact wide_coarse_distinct_p018_b012 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb14 : c.val < 30
    · exact wide_coarse_distinct_p018_b013 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb15 : c.val < 31
    · exact wide_coarse_distinct_p018_b014 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb16 : c.val < 33
    · exact wide_coarse_distinct_p018_b014 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb17 : c.val < 36
    · exact wide_coarse_distinct_p018_b015 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb18 : c.val < 37
    · exact wide_coarse_distinct_p018_b016 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb19 : c.val < 38
    · exact wide_coarse_distinct_p018_b017 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb20 : c.val < 39
    · exact wide_coarse_distinct_p018_b018 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb21 : c.val < 41
    · exact wide_coarse_distinct_p018_b019 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb22 : c.val < 44
    · exact wide_coarse_distinct_p019_b022 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb23 : c.val < 45
    · exact wide_coarse_distinct_p018_b021 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb24 : c.val < 46
    · exact wide_coarse_distinct_p018_b021 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb25 : c.val < 47
    · exact wide_coarse_distinct_p018_b022 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb26 : c.val < 48
    · exact wide_coarse_distinct_p019_b026 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb27 : c.val < 49
    · exact wide_coarse_distinct_p019_b027 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb28 : c.val < 50
    · exact wide_coarse_distinct_p018_b025 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb29 : c.val < 51
    · exact wide_coarse_distinct_p018_b025 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb30 : c.val < 56
    · exact coarse_distinct_p019_b030 p hpa hpb c (by omega) hb30 hn63 hn87 X hX
    by_cases hb31 : c.val < 58
    · exact coarse_distinct_p019_b031 p hpa hpb c (by omega) hb31 hn63 hn87 X hX
    by_cases hb32 : c.val < 65
    · exact coarse_distinct_p019_b032 p hpa hpb c (by omega) hb32 hn63 hn87 X hX
    by_cases hb33 : c.val < 68
    · exact coarse_distinct_p019_b033 p hpa hpb c (by omega) hb33 hn63 hn87 X hX
    by_cases hb34 : c.val < 70
    · exact coarse_distinct_p019_b034 p hpa hpb c (by omega) hb34 hn63 hn87 X hX
    by_cases hb35 : c.val < 72
    · exact coarse_distinct_p019_b035 p hpa hpb c (by omega) hb35 hn63 hn87 X hX
    by_cases hb36 : c.val < 75
    · exact coarse_distinct_p019_b036 p hpa hpb c (by omega) hb36 hn63 hn87 X hX
    by_cases hb37 : c.val < 76
    · exact coarse_distinct_p019_b037 p hpa hpb c (by omega) hb37 hn63 hn87 X hX
    by_cases hb38 : c.val < 78
    · exact coarse_distinct_p019_b038 p hpa hpb c (by omega) hb38 hn63 hn87 X hX
    by_cases hb39 : c.val < 80
    · exact coarse_distinct_p019_b039 p hpa hpb c (by omega) hb39 hn63 hn87 X hX
    by_cases hb40 : c.val < 81
    · exact coarse_distinct_p019_b040 p hpa hpb c (by omega) hb40 hn63 hn87 X hX
    by_cases hb41 : c.val < 82
    · exact coarse_distinct_p019_b041 p hpa hpb c (by omega) hb41 hn63 hn87 X hX
    by_cases hb42 : c.val < 85
    · exact coarse_distinct_p019_b042 p hpa hpb c (by omega) hb42 hn63 hn87 X hX
    exact coarse_distinct_p019_b043 p hpa hpb c (by omega) (by omega) hn63 hn87 X hX
  have hp : ∀ c : Fin 88, c=63 ∨ c=87 → ∀ X,
      OrderedChart p (92547/50000 : ℝ) (17037/10000 : ℝ) (1601/2000 : ℝ) X (distinctOrders c) (fun _ _ => true) →
      ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by
    intro c hc
    rcases hc with rfl|rfl
    · exact coarse_distinct_p019_positive63 p hpa hpb
    · exact coarse_distinct_p019_positive87 p hpa hpb
  exact ⟨distinct_chart_positive_of_cases p (92547/50000 : ℝ) (17037/10000 : ℝ) (1601/2000 : ℝ) hex,
    positive_chart_ratio_of_cases p (92547/50000 : ℝ) (17037/10000 : ℝ) (1601/2000 : ℝ) hp⟩

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (79/16 : ℝ) ≤ p) (hpb : p ≤ (5 : ℝ)) :
    (∀ X orders signs, OrderedChart p (92547/50000 : ℝ) (17037/10000 : ℝ) (1601/2000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (92547/50000 : ℝ) (17037/10000 : ℝ) (1601/2000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p019 p hpa hpb

#print axioms solution
