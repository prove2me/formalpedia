-- Prove2me | solution 2 for Formalism.L2.SG.Pf.Weil.QuotInt.measurable_fib
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:58:58.77857+00:00
-- url     : https://prove2.me/submissions/e6d7d262-26f8-4c69-9961-7a5eb5bcabac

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
theorem solution (κ : Measure H) [SFinite κ] {f : G → ℝ≥0∞} (hf : Measurable f) :
    Measurable (fib κ f) := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
  | (try unfold fib; first | fun_prop | continuity | measurability | simp_all | aesop)
