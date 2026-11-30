-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T13:18:50.028872+00:00
-- url     : https://prove2.me/submissions/9f81f4e2-8f35-4d9c-978e-a210175169ce

import Theorems.hex_54.hex_c6.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_00
import Theorems.hex_3d.hex_15.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_01
import Theorems.hex_d8.hex_2d.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_10
import Theorems.hex_db.hex_92.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_1100
import Theorems.hex_55.hex_3e.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_11010
import Theorems.hex_7b.hex_b8.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_11011
import Theorems.hex_72.hex_fa.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_1110
import Theorems.hex_93.hex_b9.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_111100
import Theorems.hex_18.hex_d5.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_111101
import Theorems.hex_a2.hex_88.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_111110
import Theorems.hex_1a.hex_2e.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_1111110
import Theorems.hex_63.hex_02.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_1111111
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Fin.VecNotation

open scoped BigOperators

theorem solution :
    ∀ u : Fin 3 → ℝ, (∑ i,u i)=1 → u 2≤u 1 → u 1≤u 0 → 1/10≤u 2 → u 0≤47/100 →
      ∀ t : ℝ, 0≤t → t≤1 →
        let q := Real.log 3/Real.log 2
        let r := 1/(q-1)
        let z := fun l : Fin 3 => 3*u l-1
        let S := ∑ l,z l^2
        let β := fun l : Fin 3 => 1/3+(-9411/5000+(-3523/10000)*S)*z l+
          (-35747/10000)*(z l^2-S/3)
        let U := t*u 1/u 0
        let V := (1-t)*u 1/u 2
        |U^r+V^r-1|^q < β 1+β 0*U^(r+1)+β 2*V^(r+1) := by
  intro u hs h21 h10 hlo hhi t ht₀ ht₁
  have H : u 0 + u 1 + u 2 = 1 := by simpa only [Fin.sum_univ_three] using hs
  have ha₀ : 1/3≤u 0 := by linarith only [H,h21,h10]
  have hb₀ : 53/200≤u 1 := by linarith only [H,h21,hhi]
  have hb₁ : u 1≤47/100 := h10.trans hhi
  rcases le_total (u 1) (147/400:ℝ) with hSplit | hSplit
  · rcases le_total (u 0) (241/600:ℝ) with hSplit0 | hSplit0
    · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_00 u hs h21 h10 hlo hhi t ht₀ ht₁ ha₀ hSplit0 hb₀ hSplit ht₀ ht₁
    · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_01 u hs h21 h10 hlo hhi t ht₀ ht₁ hSplit0 hhi hb₀ hSplit ht₀ ht₁
  · rcases le_total (u 0) (241/600:ℝ) with hSplit1 | hSplit1
    · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_10 u hs h21 h10 hlo hhi t ht₀ ht₁ ha₀ hSplit1 hSplit hb₁ ht₀ ht₁
    · rcases le_total (u 1) (67/160:ℝ) with hSplit11 | hSplit11
      · rcases le_total (t) (1/2:ℝ) with hSplit110 | hSplit110
        · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_1100 u hs h21 h10 hlo hhi t ht₀ ht₁ hSplit1 hhi hSplit hSplit11 ht₀ hSplit110
        · rcases le_total (t) (3/4:ℝ) with hSplit1101 | hSplit1101
          · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_11010 u hs h21 h10 hlo hhi t ht₀ ht₁ hSplit1 hhi hSplit hSplit11 hSplit110 hSplit1101
          · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_11011 u hs h21 h10 hlo hhi t ht₀ ht₁ hSplit1 hhi hSplit hSplit11 hSplit1101 ht₁
      · rcases le_total (u 0) (523/1200:ℝ) with hSplit111 | hSplit111
        · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_1110 u hs h21 h10 hlo hhi t ht₀ ht₁ hSplit1 hSplit111 hSplit11 hb₁ ht₀ ht₁
        · rcases le_total (t) (1/2:ℝ) with hSplit1111 | hSplit1111
          · rcases le_total (u 1) (711/1600:ℝ) with hSplit11110 | hSplit11110
            · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_111100 u hs h21 h10 hlo hhi t ht₀ ht₁ hSplit111 hhi hSplit11 hSplit11110 ht₀ hSplit1111
            · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_111101 u hs h21 h10 hlo hhi t ht₀ ht₁ hSplit111 hhi hSplit11110 hb₁ ht₀ hSplit1111
          · rcases le_total (t) (3/4:ℝ) with hSplit11111 | hSplit11111
            · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_111110 u hs h21 h10 hlo hhi t ht₀ ht₁ hSplit111 hhi hSplit11 hb₁ hSplit1111 hSplit11111
            · rcases le_total (t) (7/8:ℝ) with hSplit111111 | hSplit111111
              · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_1111110 u hs h21 h10 hlo hhi t ht₀ ht₁ hSplit111 hhi hSplit11 hb₁ hSplit11111 hSplit111111
              · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_1_region_1111111 u hs h21 h10 hlo hhi t ht₀ ht₁ hSplit111 hhi hSplit11 hb₁ hSplit111111 ht₁

#print axioms solution
