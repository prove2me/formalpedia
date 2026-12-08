-- Prove2me | solution 3 for ReciprocityTheory.ChartRestriction.G.I2.tof_box_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T11:29:02.199372+00:00
-- url     : https://prove2.me/submissions/efc4f614-c293-46e9-8adc-9a40b5f1eae0

import Mathlib
import Definitions.hex_88.hex_be.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TofTorMkCIsQuotientMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open MeasureTheory Complex UnitAddTorus Topology
noncomputable section
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_9
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_10
attribute [local instance] ReciprocityTheory.ChartRestriction.G.I2._p2m_local_instance_b5c8b9ef31_12
theorem solution (d : ℕ) : MeasurableSet {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc (0 : ℝ) 1} := by
  try intros
  first
  | fun_prop
  | continuity
  | measurability
  | simp_all
  | aesop
