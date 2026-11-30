-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.FM.cont_uMat
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T04:44:41.534611+00:00
-- url     : https://prove2.me/submissions/e78212be-d93e-42cf-904c-b8426373e2fc

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_c2.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FrameMeasStatementPfA
import Theorems.hex_0b.hex_5c.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FM_cont_inv

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.FM
open NumberField Matrix MeasureTheory Topology ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.FD.FrameDegreeData
  ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.L2DbarEstimates ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.MI
noncomputable section
attribute [local instance] Classical.propDecidable
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.FM
theorem _root_.solution {α : Type*} [TopologicalSpace α] {n : ℕ} {g : α → Matrix (Fin n) (Fin n) ℂ}
    (hg : Continuous g) (hd : ∀ a c, (blk (g a) c).det ≠ 0) : Continuous fun a => uMat (g a) := by
  refine continuous_pi fun j => continuous_pi fun c => ?_
  simp only [uMat, Matrix.of_apply]
  split_ifs with h1 h2
  · exact continuous_const
  · have hb : Continuous fun a => blk (g a) c := by
      unfold blk
      exact hg.matrix_submatrix _ _
    have hi := cont_inv hb (fun a => hd a c)
    have hr : Continuous fun a => rowc (g a) c := by
      unfold rowc
      exact continuous_pi fun m => (continuous_apply _).comp ((continuous_apply c).comp hg)
    exact ((continuous_apply (⟨j, h2⟩ : Fin c)).comp (hr.matrix_vecMul hi)).neg
  · exact continuous_const
end ReciprocityTheory.ChartRestriction.G.AR.Up.FM
