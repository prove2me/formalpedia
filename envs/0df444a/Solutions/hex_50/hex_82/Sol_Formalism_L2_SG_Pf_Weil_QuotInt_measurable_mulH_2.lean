-- Prove2me | solution 2 for Formalism.L2.SG.Pf.Weil.QuotInt.measurable_mulH
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T07:42:08.201861+00:00
-- url     : https://prove2.me/submissions/fa5d4aa5-208f-401d-8fcb-d453049a2c70

import Mathlib
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Measure Topology Set Filter
open scoped ENNReal NNReal Pointwise
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Weil
open Formalism.L2.SG.Pf.Weil.QuotInt
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [T2Space G] [SecondCountableTopology G] [MeasurableSpace G]
  [BorelSpace G] {H : Subgroup G}
theorem solution : Measurable (fun p : G × H => p.1 * (p.2 : G)) := by 
  first | fun_prop | measurability | exact measurable_const | exact measurable_id | exact aemeasurable_const
