-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.FM.cont_uOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T07:06:44.769358+00:00
-- url     : https://prove2.me/submissions/c2d2d98f-bc72-4e71-a04b-cf8b864e17e4

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_c2.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FrameMeasStatementPfA
import Theorems.hex_98.hex_cb.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FM_cont_uMat
import Theorems.hex_67.hex_08.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FM_cont_gram
import Theorems.hex_a3.hex_68.Thm_ReciprocityTheory_ChartRestriction_G_FD_FourierCoefficientDomain_cont_gram
import Theorems.hex_7f.hex_79.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_blk_det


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
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} (X : Data E r)
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.FM
theorem _root_.solution (τ : X.Ψ) : Continuous fun y : X.dom => uOf X y.1 τ := by
  have hg : Continuous fun y : X.dom => gram τ.1 X.Gm (mat y.1 τ) := (cont_gram X τ).comp continuous_subtype_val
  exact cont_uMat hg fun y c => blk_det X y.2 τ c
end ReciprocityTheory.ChartRestriction.G.AR.Up.FM
