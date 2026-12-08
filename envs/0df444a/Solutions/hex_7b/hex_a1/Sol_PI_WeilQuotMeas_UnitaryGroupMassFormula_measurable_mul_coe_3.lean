-- Prove2me | solution 3 for PI.WeilQuotMeas.UnitaryGroupMassFormula.measurable_mul_coe
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:16:31.324136+00:00
-- url     : https://prove2.me/submissions/df9ce35e-4158-4a86-9363-db10f96344e4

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
theorem solution : Measurable (fun p : G × H => p.1 * (p.2 : G)) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
