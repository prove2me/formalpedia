-- Prove2me | solution 1 for HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_2
-- status  : ACCEPTED   (prove)
-- author  : @DavidDenisov
-- created : 2026-11-28T12:39:15.928571+00:00
-- url     : https://prove2.me/submissions/d05a8a01-3c9c-47a9-89f2-e3f3156000b4

import Theorems.hex_ee.hex_b8.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_2_region_00
import Theorems.hex_e8.hex_ae.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_2_region_01
import Theorems.hex_4a.hex_dc.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_2_region_10
import Theorems.hex_8f.hex_9b.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_2_region_110
import Theorems.hex_e0.hex_03.Thm_HlawkaSchatten_LpThreshold_positive_width_critical_regular_zero_weight_shell_variation_chart_2_region_111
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
        let U := t*u 2/u 0
        let V := (1-t)*u 2/u 1
        |U^r+V^r-1|^q < β 2+β 0*U^(r+1)+β 1*V^(r+1) := by
  intro u hs h21 h10 hlo hhi t ht₀ ht₁
  have H : u 0 + u 1 + u 2 = 1 := by simpa only [Fin.sum_univ_three] using hs
  have ha₀ : 1/3≤u 0 := by linarith only [H,h21,h10]
  have hb₀ : 53/200≤u 1 := by linarith only [H,h21,hhi]
  have hb₁ : u 1≤47/100 := h10.trans hhi
  rcases le_total (u 1) (147/400:ℝ) with hSplit | hSplit
  · rcases le_total (t) (1/2:ℝ) with hSplit0 | hSplit0
    · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_2_region_00 u hs h21 h10 hlo hhi t ht₀ ht₁ ha₀ hhi hb₀ hSplit ht₀ hSplit0
    · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_2_region_01 u hs h21 h10 hlo hhi t ht₀ ht₁ ha₀ hhi hb₀ hSplit hSplit0 ht₁
  · rcases le_total (u 0) (241/600:ℝ) with hSplit1 | hSplit1
    · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_2_region_10 u hs h21 h10 hlo hhi t ht₀ ht₁ ha₀ hSplit1 hSplit hb₁ ht₀ ht₁
    · rcases le_total (u 1) (67/160:ℝ) with hSplit11 | hSplit11
      · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_2_region_110 u hs h21 h10 hlo hhi t ht₀ ht₁ hSplit1 hhi hSplit hSplit11 ht₀ ht₁
      · exact HlawkaSchatten.LpThreshold.positive_width_critical_regular_zero_weight_shell_variation_chart_2_region_111 u hs h21 h10 hlo hhi t ht₀ ht₁ hSplit1 hhi hSplit11 hb₁ ht₀ ht₁

#print axioms solution
