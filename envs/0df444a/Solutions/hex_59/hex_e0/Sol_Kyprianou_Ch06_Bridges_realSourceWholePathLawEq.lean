-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.realSourceWholePathLawEq
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T12:04:32.301774+00:00
-- url     : https://prove2.me/submissions/2b12260f-6004-4bfe-8078-b421af9937ef

import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Theorems.hex_a5.hex_44.Thm_Kyprianou_Ch06_realLevyComponentsToPublished
import Theorems.hex_06.hex_f9.Thm_Kyprianou_Ch06_zeroTimeNormalisationAeEq
import Theorems.hex_ec.hex_ab.Thm_Kyprianou_Ch02_levyWholePathLawEqOfMarginalLawsV1
open MeasureTheory ProbabilityTheory Filter
open scoped NNReal
set_option autoImplicit false

/-- Equality of every marginal of two Chapter 6 Lévy processes determines their entire coordinate path law. -/
theorem solution
    {Ω Λ : Type} [MeasurableSpace Ω] [MeasurableSpace Λ]
    (P : Measure Ω) (Q : Measure Λ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (X : NNReal → Ω → ℝ) (Y : NNReal → Λ → ℝ)
    (hX : Kyprianou.Ch06.IsRealLevyProcess P X)
    (hY : Kyprianou.Ch06.IsRealLevyProcess Q Y)
    (hl : ∀ t, P.map (X t) = Q.map (Y t)) :
    P.map (fun w t => X t w) = Q.map (fun w t => Y t w) := by
  have h1 := Kyprianou.Ch06.zeroTimeNormalisationAeEq P X hX.2.1
  have h2 := Kyprianou.Ch06.zeroTimeNormalisationAeEq Q Y hY.2.1
  let U : NNReal → Ω → ℝ := fun t w => if t = 0 then 0 else X t w
  let V : NNReal → Λ → ℝ := fun t w => if t = 0 then 0 else Y t w
  have hu : IsLevyProcess U P :=
    Kyprianou.Ch06.realLevyComponentsToPublished P X hX.1 hX.2.1 hX.2.2.1 hX.2.2.2.1 hX.2.2.2.2
  have hv : IsLevyProcess V Q :=
    Kyprianou.Ch06.realLevyComponentsToPublished Q Y hY.1 hY.2.1 hY.2.2.1 hY.2.2.2.1 hY.2.2.2.2
  have hm (t : NNReal) : P.map (U t) = Q.map (V t) := by
    calc
      _ = P.map (X t) := Measure.map_congr (h1.mono fun w hw => hw t)
      _ = Q.map (Y t) := hl t
      _ = _ := (Measure.map_congr (h2.mono fun w hw => hw t)).symm
  calc
    _ = P.map (fun w t => U t w) := (Measure.map_congr (h1.mono fun w hw => funext hw)).symm
    _ = Q.map (fun w t => V t w) := Kyprianou.Ch02.levyWholePathLawEqOfMarginalLawsV1 P Q U V hu hv hm
    _ = _ := Measure.map_congr (h2.mono fun w hw => funext hw)
