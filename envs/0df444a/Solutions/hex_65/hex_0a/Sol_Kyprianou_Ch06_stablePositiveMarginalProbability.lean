-- Prove2me | solution 1 for Kyprianou.Ch06.stablePositiveMarginalProbability
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T23:32:59.957925+00:00
-- url     : https://prove2.me/submissions/7d2bae26-6692-4e62-9604-1ea203bef181

import Theorems.hex_eb.hex_9a.Thm_Kyprianou_Ch06_stablePositiveLaplaceMarginalScaling
import Theorems.hex_7d.hex_cc.Thm_Kyprianou_Ch06_stableUnitTimePositivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Definitions.hex_cd.hex_69.Def_Kyprianou_Ch06_IndexedExcursion
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real)
    (alpha : Real)
    (hAlpha : 1 < alpha ∧ alpha < 2)
    (hX : IsRealLevyProcess P X)
    (hStable : ∀ (t : NNReal) (lambda : Real), 0 ≤ lambda →
      (∫ omega,
        Real.exp (lambda * X t omega) ∂P) =
        Real.exp ((t : Real) * (lambda ^ alpha))) :
    (∀ t : NNReal, 0 < t →
      P {omega | 0 ≤ X t omega} =
        ENNReal.ofReal (1 / alpha)) := by
  have hScale := stablePositiveLaplaceMarginalScaling P X alpha hAlpha hX hStable
  have hUnit := stableUnitTimePositivity P X alpha hAlpha hX hStable
  intro t ht
  let c : ℝ := (t : ℝ) ^ (1 / alpha)
  have hc : 0 < c := Real.rpow_pos_of_pos (by exact_mod_cast ht) _
  have hm : Measurable (fun w => c * X 1 w) := measurable_const.mul (hX.1 1)
  have he := congrArg (fun Q : Measure ℝ => Q (Ici 0)) (hScale t ht)
  rw [Measure.map_apply (hX.1 t) measurableSet_Ici,
    Measure.map_apply hm measurableSet_Ici] at he
  change P {w | 0 ≤ X t w} = P {w | 0 ≤ c * X 1 w} at he
  have hs : {w | 0 ≤ c * X 1 w} = {w | 0 ≤ X 1 w} := by
    ext w
    exact mul_nonneg_iff_of_pos_left hc
  rw [he, hs, hUnit]
