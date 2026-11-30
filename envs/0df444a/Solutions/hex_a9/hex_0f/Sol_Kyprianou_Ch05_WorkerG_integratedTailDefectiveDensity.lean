-- Prove2me | solution 1 for Kyprianou.Ch05.WorkerG.integratedTailDefectiveDensity
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-28T15:49:53.870877+00:00
-- url     : https://prove2.me/submissions/1c2e7375-d8a0-4d4a-bdce-6a7dfd8279fd

import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.AEDisjoint
import Mathlib.MeasureTheory.Measure.Restrict
import Mathlib.MeasureTheory.Measure.Map
import Mathlib.MeasureTheory.Measure.AEMeasurable
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Definitions.hex_c0.hex_c9.Def_Kyprianou_Ch05_RenewalEpochProcess
import Definitions.hex_d8.hex_0e.Def_Kyprianou_Ch05_RenewalMeasure
import Definitions.hex_42.hex_f5.Def_Kyprianou_Ch05_RiskConditionalPassage
import Definitions.hex_87.hex_70.Def_Kyprianou_Ch01_LevyTripletExponent
import Definitions.hex_75.hex_7a.Def_LeanLevy_Processes_LevyProcess
import Definitions.hex_54.hex_7a.Def_Kyprianou_Ch05_KilledSubordinatorPotential
import Definitions.hex_d0.hex_4a.Def_Kyprianou_Ch05_FirstPassageObservables
import Definitions.hex_93.hex_3c.Def_AvramDividend_Classical_SpectrallyNegativeLevy
import Definitions.hex_9c.hex_c1.Def_Kyprianou_Ch03_EntryAndHittingTimes
import Definitions.hex_44.hex_14.Def_Kyprianou_Ch03_CompletedNaturalFiltration

open MeasureTheory Set Filter Function
open scoped ENNReal NNReal
set_option autoImplicit false
open MeasureTheory Set Filter
open Set MeasureTheory
open scoped NNReal ENNReal
open scoped ENNReal NNReal Topology
open MeasureTheory Set Function Filter ProbabilityTheory
open MeasureTheory Set Filter AvramDividend.Classical
open Kyprianou.Ch05

theorem solution
    (nu : Measure ℝ) (m d : ℝ) (hm : 0 < m) (hd : 0 < d)
    (hfin : ∀ z > 0, nu (Ioi z) ≠ ⊤) :
    ((volume : Measure ℝ).restrict (Ioi 0)).withDensity
      (fun z => ENNReal.ofReal (1/d) * nu (Ioi z)) =
    ENNReal.ofReal (m/d) • ascendingRecordJumpDistribution nu m := by
  unfold ascendingRecordJumpDistribution
  rw [← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
  change 0 < z at hz
  rw [Pi.smul_apply, smul_eq_mul]
  conv_lhs => rw [← ENNReal.ofReal_toReal (hfin z hz)]
  rw [
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ 1/d),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ m/d)]
  congr 1
  field_simp
