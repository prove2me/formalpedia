-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OntoJ.TL_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T16:38:08.114049+00:00
-- url     : https://prove2.me/submissions/48cf0230-2eb9-4d85-a4eb-70c75072169e

import Definitions.hex_0b.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfI
import Definitions.hex_50.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfJ

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up
open NumberField Complex Matrix Topology Filter MeasureTheory Set ReciprocityTheory.ChartRestriction.G.FD
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up.OntoB ReciprocityTheory.ChartRestriction.G.AR.Up.OntoH
  ReciprocityTheory.ChartRestriction.G.AR.Up.OntoI
open scoped ComplexConjugate ContDiff ENNReal InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.AR.Up.OntoJ
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
variable {α : Type*} [MeasurableSpace α] {ν : Measure α}
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OntoJ
theorem _root_.solution {f : α → ℂ} (h : MemLp f 2 ν) : TL ν f = h.toLp f := by
  unfold TL
  rw [dif_pos h]
end ReciprocityTheory.ChartRestriction.G.AR.Up.OntoJ
