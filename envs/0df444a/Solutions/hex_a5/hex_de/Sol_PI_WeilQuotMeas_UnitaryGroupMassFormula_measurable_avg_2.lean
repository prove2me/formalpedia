-- Prove2me | solution 2 for PI.WeilQuotMeas.UnitaryGroupMassFormula.measurable_avg
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:43:24.173808+00:00
-- url     : https://prove2.me/submissions/f2e2a396-22e0-4eeb-a0ea-a0661cb8f1d4

import Mathlib
import Definitions.hex_fe.hex_2c.Def_Formalism_PeriodIntegrals_WeilQuotMeas
import Definitions.hex_a3.hex_30.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientMeasure_StepBruhat
import Definitions.hex_cc.hex_38.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_WeilQuotientMeasure_LintegralMulAvgComm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Topology
open scoped ENNReal Pointwise
open PI PI.WeilQuotMeas PI.WeilQuotMeas.UnitaryGroupMassFormula
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {H : Subgroup G}
theorem solution (ν : Measure H) [SFinite ν] {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fun g : G => ∫⁻ h, f (g * (h : G)) ∂ν) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
