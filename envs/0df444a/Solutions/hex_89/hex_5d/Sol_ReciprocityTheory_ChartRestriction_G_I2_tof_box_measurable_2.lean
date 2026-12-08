-- Prove2me | solution 2 for ReciprocityTheory.ChartRestriction.G.I2.tof_box_measurable
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T23:47:11.582187+00:00
-- url     : https://prove2.me/submissions/01bb067b-4397-494e-ae1c-bcc4a1d4cd78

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
  first | continuity | measurability | simp
