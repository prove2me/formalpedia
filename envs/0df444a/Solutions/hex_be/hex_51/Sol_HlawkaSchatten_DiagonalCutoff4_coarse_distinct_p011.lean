-- Prove2me | solution 1 for HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p011
-- status  : ACCEPTED   (prove)
-- author  : @shivm
-- created : 2026-10-28T23:58:24.284138+00:00
-- url     : https://prove2.me/submissions/0cdb1a90-07d7-4150-8972-f212a02d2af6

import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Theorems.hex_52.hex_84.Thm_HlawkaSchatten_DiagonalCutoff4_ordered_chart_weaken_parameters
import Theorems.hex_e3.hex_4a.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b000
import Theorems.hex_d7.hex_52.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b001
import Theorems.hex_b7.hex_89.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b002
import Theorems.hex_bd.hex_93.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b003
import Theorems.hex_ff.hex_a4.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b004
import Theorems.hex_18.hex_85.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p011_b005
import Theorems.hex_ea.hex_24.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b006
import Theorems.hex_e7.hex_9f.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p011_b007
import Theorems.hex_95.hex_9e.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p011_b008
import Theorems.hex_fe.hex_1e.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b009
import Theorems.hex_48.hex_71.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b010
import Theorems.hex_78.hex_cb.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b011
import Theorems.hex_5c.hex_15.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b012
import Theorems.hex_bc.hex_25.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p011_b013
import Theorems.hex_db.hex_29.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b015
import Theorems.hex_7d.hex_62.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b016
import Theorems.hex_ea.hex_89.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b017
import Theorems.hex_f6.hex_2d.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b018
import Theorems.hex_8d.hex_37.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b019
import Theorems.hex_77.hex_d1.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b020
import Theorems.hex_da.hex_47.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b021
import Theorems.hex_44.hex_91.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b022
import Theorems.hex_e4.hex_ff.Thm_HlawkaSchatten_DiagonalCutoff4_wide_coarse_distinct_p010_b023
import Theorems.hex_68.hex_31.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b024
import Theorems.hex_47.hex_dc.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b025
import Theorems.hex_7c.hex_75.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b026
import Theorems.hex_fb.hex_98.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b027
import Theorems.hex_4d.hex_cc.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b028
import Theorems.hex_ff.hex_61.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b029
import Theorems.hex_4f.hex_61.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b030
import Theorems.hex_98.hex_d4.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b031
import Theorems.hex_ee.hex_5a.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b032
import Theorems.hex_ee.hex_a3.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b033
import Theorems.hex_57.hex_9d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b034
import Theorems.hex_19.hex_0d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b035
import Theorems.hex_8d.hex_2d.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_b036
import Theorems.hex_4c.hex_53.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_positive63
import Theorems.hex_b6.hex_da.Thm_HlawkaSchatten_DiagonalCutoff4_coarse_distinct_p011_positive87
import Theorems.hex_1c.hex_c1.Thm_HlawkaSchatten_DiagonalCutoff4_distinct_chart_positive_of_cases
import Theorems.hex_90.hex_13.Thm_HlawkaSchatten_DiagonalCutoff4_positive_chart_ratio_of_cases
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
open HlawkaSchatten.DiagonalConstruction HlawkaSchatten.DiagonalCutoff6
namespace HlawkaSchatten.DiagonalCutoff4
theorem coarse_distinct_p011 (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) :
    (∀ X orders signs, OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  have hex : ∀ c : Fin 88, c ≠ 63 → c ≠ 87 → ∀ X, OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X (distinctOrders c) (distinctSigns c) → False := by
    intro c hn63 hn87 X hX
    by_cases hb0 : c.val < 3
    · exact wide_coarse_distinct_p010_b000 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb1 : c.val < 5
    · exact wide_coarse_distinct_p010_b001 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb2 : c.val < 7
    · exact wide_coarse_distinct_p010_b002 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb3 : c.val < 9
    · exact wide_coarse_distinct_p010_b003 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb4 : c.val < 11
    · exact wide_coarse_distinct_p010_b004 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb5 : c.val < 13
    · exact wide_coarse_distinct_p011_b005 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb6 : c.val < 15
    · exact wide_coarse_distinct_p010_b006 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb7 : c.val < 17
    · exact wide_coarse_distinct_p011_b007 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb8 : c.val < 19
    · exact wide_coarse_distinct_p011_b008 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb9 : c.val < 20
    · exact wide_coarse_distinct_p010_b009 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb10 : c.val < 21
    · exact wide_coarse_distinct_p010_b010 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb11 : c.val < 22
    · exact wide_coarse_distinct_p010_b011 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb12 : c.val < 25
    · exact wide_coarse_distinct_p010_b012 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb13 : c.val < 27
    · exact wide_coarse_distinct_p011_b013 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb14 : c.val < 28
    · exact wide_coarse_distinct_p010_b015 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb15 : c.val < 29
    · exact wide_coarse_distinct_p010_b016 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb16 : c.val < 30
    · exact wide_coarse_distinct_p010_b017 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb17 : c.val < 32
    · exact wide_coarse_distinct_p010_b018 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb18 : c.val < 34
    · exact wide_coarse_distinct_p010_b019 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb19 : c.val < 37
    · exact wide_coarse_distinct_p010_b020 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb20 : c.val < 38
    · exact wide_coarse_distinct_p010_b021 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb21 : c.val < 39
    · exact wide_coarse_distinct_p010_b022 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb22 : c.val < 41
    · exact wide_coarse_distinct_p010_b022 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb23 : c.val < 43
    · exact wide_coarse_distinct_p010_b023 p (by linarith only [hpa]) (by linarith only [hpb])
        c (by omega) (by omega) hn63 hn87 X (ordered_chart_weaken_parameters
          (by linarith only [hpa]) hX (by norm_num) (by norm_num) (by norm_num))
    by_cases hb24 : c.val < 46
    · exact coarse_distinct_p011_b024 p hpa hpb c (by omega) hb24 hn63 hn87 X hX
    by_cases hb25 : c.val < 54
    · exact coarse_distinct_p011_b025 p hpa hpb c (by omega) hb25 hn63 hn87 X hX
    by_cases hb26 : c.val < 62
    · exact coarse_distinct_p011_b026 p hpa hpb c (by omega) hb26 hn63 hn87 X hX
    by_cases hb27 : c.val < 66
    · exact coarse_distinct_p011_b027 p hpa hpb c (by omega) hb27 hn63 hn87 X hX
    by_cases hb28 : c.val < 68
    · exact coarse_distinct_p011_b028 p hpa hpb c (by omega) hb28 hn63 hn87 X hX
    by_cases hb29 : c.val < 69
    · exact coarse_distinct_p011_b029 p hpa hpb c (by omega) hb29 hn63 hn87 X hX
    by_cases hb30 : c.val < 71
    · exact coarse_distinct_p011_b030 p hpa hpb c (by omega) hb30 hn63 hn87 X hX
    by_cases hb31 : c.val < 73
    · exact coarse_distinct_p011_b031 p hpa hpb c (by omega) hb31 hn63 hn87 X hX
    by_cases hb32 : c.val < 78
    · exact coarse_distinct_p011_b032 p hpa hpb c (by omega) hb32 hn63 hn87 X hX
    by_cases hb33 : c.val < 79
    · exact coarse_distinct_p011_b033 p hpa hpb c (by omega) hb33 hn63 hn87 X hX
    by_cases hb34 : c.val < 81
    · exact coarse_distinct_p011_b034 p hpa hpb c (by omega) hb34 hn63 hn87 X hX
    by_cases hb35 : c.val < 85
    · exact coarse_distinct_p011_b035 p hpa hpb c (by omega) hb35 hn63 hn87 X hX
    exact coarse_distinct_p011_b036 p hpa hpb c (by omega) (by omega) hn63 hn87 X hX
  have hp : ∀ c : Fin 88, c=63 ∨ c=87 → ∀ X,
      OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X (distinctOrders c) (fun _ _ => true) →
      ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j := by
    intro c hc
    rcases hc with rfl|rfl
    · exact coarse_distinct_p011_positive63 p hpa hpb
    · exact coarse_distinct_p011_positive87 p hpa hpb
  exact ⟨distinct_chart_positive_of_cases p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) hex,
    positive_chart_ratio_of_cases p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) hp⟩

end HlawkaSchatten.DiagonalCutoff4
open HlawkaSchatten.DiagonalCutoff4 HlawkaSchatten.DiagonalCutoff6

theorem solution (p : ℝ) (hpa : (71/16 : ℝ) ≤ p) (hpb : p ≤ (9/2 : ℝ)) :
    (∀ X orders signs, OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X orders signs →
      (∀ h, signs 0 h=true) → (∀ j, orders j 0=j) → signs=(fun _ _ => true)) ∧
    (∀ X orders, OrderedChart p (41087/25000 : ℝ) (89829/50000 : ℝ) (19517/25000 : ℝ) X orders (fun _ _ => true) →
      (∀ j, orders j 0=j) → ∀ j h, j ≠ h → |pair X j h| ≤ (2/5:ℝ)*pair X j j) := by
  exact HlawkaSchatten.DiagonalCutoff4.coarse_distinct_p011 p hpa hpb

#print axioms solution
