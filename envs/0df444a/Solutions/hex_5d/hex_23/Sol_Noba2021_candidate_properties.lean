-- Prove2me | solution 1 for Noba2021.candidate_properties
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T15:49:34.350831+00:00
-- url     : https://prove2.me/submissions/1309b5a3-765c-4d55-b1b9-b1274b276db2

import Definitions.hex_6c.hex_32.Def_Noba2021_DoubleBarrier_Model
import Theorems.hex_70.hex_b0.Thm_Noba2021_Bridges_antitoneBarrierThreshold
import Theorems.hex_e6.hex_2b.Thm_Noba2021_Bridges_barrierThresholdContinuous
import Theorems.hex_32.hex_a5.Thm_Noba2021_Bridges_drawdownDiscountBasic
import Theorems.hex_71.hex_e7.Thm_Noba2021_Bridges_drawdownDiscountAtZero
import Theorems.hex_15.hex_87.Thm_Noba2021_Bridges_drawdownDiscountContinuous
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter Noba2021
open scoped NNReal ENNReal Topology
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℝ≥0 mΩ) (M : Model P F) (_hM : Base M) (q : ℝ) (hq : 0 < q)
    (_hreg : ExitRegular M q) (β : ℝ) (hβ : 1 < β) :
    let a := candidate M q β;
    let S := {b : ℝ | 0 < b ∧ β * nu M q b ≤ 1};
    S.Nonempty ∧ BddBelow S ∧ 0 ≤ a ∧ Eligible M a ∧
    (∀ b > 0, b < a → 1 < β * nu M q b) ∧
    (∀ b > a, β * nu M q b ≤ 1) ∧
    AntitoneOn (nu M q) (Ioi 0) ∧ Tendsto (nu M q) atTop (𝓝 0) ∧
    (¬ BV M → 0 < a ∧ β * nu M q a = 1) := by
  dsimp only
  obtain ⟨hm,ht⟩ := Noba2021.Bridges.drawdownDiscountBasic M q hq
  obtain ⟨hs,hB,ha,hbelow,habove⟩ := Noba2021.Bridges.antitoneBarrierThreshold (nu M q) β
    (zero_lt_one.trans hβ) (hm.antitoneOn (Ioi 0)) ht
  have H (h : ¬ BV M) : 0 < candidate M q β ∧ β * nu M q (candidate M q β) = 1 :=
    Noba2021.Bridges.barrierThresholdContinuous (nu M q) β hβ (hm.antitoneOn (Ioi 0)) ht
      (Noba2021.Bridges.drawdownDiscountAtZero M q hq h)
      (Noba2021.Bridges.drawdownDiscountContinuous M q hq h).continuousOn
  have helig : Eligible M (candidate M q β) := by
    rcases lt_or_eq_of_le ha with hp | h0
    · exact Or.inl hp
    · by_cases hb : BV M
      · exact Or.inr ⟨h0.symm,hb⟩
      · exact Or.inl (H hb).1
  exact ⟨hs,hB,ha,helig,hbelow,habove,(hm.antitoneOn (Ioi 0)),ht,H⟩
