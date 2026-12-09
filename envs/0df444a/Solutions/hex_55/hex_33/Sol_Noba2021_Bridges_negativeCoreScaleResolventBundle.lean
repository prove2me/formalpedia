-- Prove2me | solution 1 for Noba2021.Bridges.negativeCoreScaleResolventBundle
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T18:42:51.583004+00:00
-- url     : https://prove2.me/submissions/41ad22ce-d569-4d90-b1cd-a1d1f0c405a0

import Theorems.hex_04.hex_c5.Thm_Renaud2019_Parisian_Bridges_positiveDiscountScaleExists
import Theorems.hex_3e.hex_93.Thm_Renaud2019_Parisian_Bridges_intervalResolventTransfer
import Theorems.hex_14.hex_d4.Thm_Noba2018_Periodic_Bridges_unboundedActualOrigin
import Theorems.hex_39.hex_23.Thm_Noba2018_Periodic_Bridges_scaleFunctionGlobalMonotone
import Theorems.hex_2b.hex_19.Thm_Noba2018_Periodic_Bridges_positiveScaleOfRiskModel
import Theorems.hex_33.hex_21.Thm_AvramDividend_Classical_scaleFunction_continuous_of_zero_origin
import Theorems.hex_47.hex_90.Thm_Noba2021_Bridges_ubvPositiveDiscountScaleC1
import Mathlib
open MeasureTheory ProbabilityTheory Set Filter AvramDividend.Classical
open Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped ENNReal NNReal
set_option autoImplicit false

theorem solution {Ω : Type} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P F)
    (hReg : Renaud2019.Parisian.UsualRiskModel L) (hRisk : Noba2018.Periodic.RiskModel L)
    (hBV : ¬ L.BoundedVariation) (q : ℝ) (hq : 0<q) :
    ∃ W : ℝ → ℝ, IsScaleFunction L q W ∧ Monotone W ∧ Continuous W ∧ ContDiffOn ℝ 1 W (Ioi 0) ∧
      (∀ a > (0:ℝ), 0<W a) ∧ (∀ x≤(0:ℝ), W x=0) ∧
      ∀ a x : ℝ, 0<a → 0≤x → x≤a → ∃ U : Measure ℝ,
        IsIntervalKilledResolvent P (shifted L.X x) q a U ∧
        U = (volume.restrict (Icc 0 a)).withDensity
          (fun y : ℝ => ENNReal.ofReal (killedIntervalDensity W a x y)) := by
  obtain ⟨W,hW,hWm⟩ := Renaud2019.Parisian.Bridges.positiveDiscountScaleExists L hReg q hq
  have h0 := Noba2018.Periodic.Bridges.unboundedActualOrigin L q hq W hW hBV
  refine ⟨W,hW,Noba2018.Periodic.Bridges.scaleFunctionGlobalMonotone L q W hW,
    AvramDividend.Classical.scaleFunction_continuous_of_zero_origin L q W hW h0,
    Noba2021.Bridges.ubvPositiveDiscountScaleC1 L q hq W hW hBV,
    Noba2018.Periodic.Bridges.positiveScaleOfRiskModel L hRisk q hq W hW,?_,?_⟩
  · intro x hx
    rcases hx.lt_or_eq with h|rfl
    · exact hW.1 x h
    · exact h0
  · intro a x ha hx hxa
    exact Renaud2019.Parisian.Bridges.intervalResolventTransfer L hReg q hq W hW a x ha hx hxa
