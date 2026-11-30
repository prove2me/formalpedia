-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OntoJ.TL_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T14:30:47.096127+00:00
-- url     : https://prove2.me/submissions/6dd1eee0-2113-4c7c-ad8a-3206bc024ce7

import Definitions.hex_0b.hex_25.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfI
import Definitions.hex_50.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfJ
import Theorems.hex_82.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OntoJ_TL_eq
import Theorems.hex_c4.hex_5d.Thm_ReciprocityTheory_L2DbarEstimates_Ck_sub
import Theorems.hex_73.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Holo_sub
import Theorems.hex_9e.hex_89.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_sub
import Theorems.hex_1e.hex_ff.Thm_ReciprocityTheory_L2DbarEstimates_WeakAdj_sub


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
theorem _root_.solution {f g : α → ℂ} (hf : MemLp f 2 ν) (hg : MemLp g 2 ν) :
    TL ν (f - g) = TL ν f - TL ν g := by
  rw [TL_eq (hf.sub hg), TL_eq hf, TL_eq hg]
  exact MemLp.toLp_sub hf hg
end ReciprocityTheory.ChartRestriction.G.AR.Up.OntoJ
