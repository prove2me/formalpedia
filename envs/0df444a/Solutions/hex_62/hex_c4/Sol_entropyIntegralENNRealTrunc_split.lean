-- Prove2me | solution 1 for entropyIntegralENNRealTrunc_split
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-30T12:08:18.682215+00:00
-- url     : https://prove2.me/submissions/66181267-4613-4107-9eba-2110bb36592b

import Definitions.hex_de.hex_10.Def_SLT_CoveringNumber
import Definitions.hex_12.hex_50.Def_SLT_MeasureInfrastructure
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Definitions.hex_9d.hex_b4.Def_SLT_MetricEntropy

set_option autoImplicit false
open Set Metric Real MeasureTheory
open scoped BigOperators ENNReal
noncomputable section
variable {A : Type*} [PseudoMetricSpace A]
theorem _root_.solution {s : Set A} {δ c D : ℝ}
    (hδc : δ ≤ c) (hcD : c ≤ D) :
    entropyIntegralENNRealTrunc s δ D =
      entropyIntegralENNRealTrunc s δ c + entropyIntegralENNRealTrunc s c D := by
  unfold entropyIntegralENNRealTrunc
  have h_union : Set.Ioc δ D = Set.Ioc δ c ∪ Set.Ioc c D := (Set.Ioc_union_Ioc_eq_Ioc hδc hcD).symm
  have h_disj : Disjoint (Set.Ioc δ c) (Set.Ioc c D) := Set.Ioc_disjoint_Ioc_of_le le_rfl
  rw [h_union]
  rw [lintegral_union measurableSet_Ioc h_disj]
