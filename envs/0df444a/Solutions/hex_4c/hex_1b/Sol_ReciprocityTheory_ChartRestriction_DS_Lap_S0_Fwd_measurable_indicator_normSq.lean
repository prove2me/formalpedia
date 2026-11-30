-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd.measurable_indicator_normSq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T13:57:07.688144+00:00
-- url     : https://prove2.me/submissions/4d50a943-26af-47a1-94bb-96f4d316f0a5

import Definitions.hex_84.hex_ac.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_ReproCoreStatement
import Definitions.hex_36.hex_9b.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_LaplaceOperators_ReproducingKernels_MeasurableIndicatorNormSq
import Theorems.hex_09.hex_18.Thm_ReciprocityTheory_ChartRestriction_DS_Lap_S0_Fwd_isClosed_setUH

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Lap ReciprocityTheory.ChartRestriction.DS.Lap.S0 ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
open Formalism.QuantumDeterminants
namespace ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
theorem _root_.solution (k r : ℕ) (Vp : Type) [NormedAddCommGroup Vp]
    (W : Mat k r → Vp)
    (hW : ContinuousOn (fun y : Mt k r => W (Matrix.of y)) {y | Matrix.of y ∈ UH (Hpk k r)}) :
    Measurable (Set.indicator {y : Mt k r | Matrix.of y ∈ UH (Hpk k r)}
      (fun y => (‖W (Matrix.of y)‖₊ : ℝ≥0∞) ^ 2)) := by
  classical
  have hC := isClosed_setUH k r
  have hf : ContinuousOn (fun y : Mt k r => (‖W (Matrix.of y)‖₊ : ℝ≥0∞) ^ 2)
      {y | Matrix.of y ∈ UH (Hpk k r)} :=
    (ENNReal.continuous_pow 2).comp_continuousOn
      ((ENNReal.continuous_coe.comp continuous_nnnorm).comp_continuousOn hW)
  have := hf.measurable_piecewise (continuousOn_const (c := (0 : ℝ≥0∞))) hC.measurableSet
  rw [← Set.piecewise_eq_indicator]
  exact this
end ReciprocityTheory.ChartRestriction.DS.Lap.S0.Fwd
