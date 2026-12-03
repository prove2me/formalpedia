-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.FM.cont_sOf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T05:29:30.795808+00:00
-- url     : https://prove2.me/submissions/2c294e88-2d63-47ca-9f72-4da3b9e12d62

import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_32.hex_39.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_MeasInvStatementPf
import Definitions.hex_c2.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FrameMeasStatementPfA
import Theorems.hex_4e.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_FM_cont_dOf
import Theorems.hex_6f.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_FD_FrameDegreeData_abs_re_pos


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
theorem _root_.solution (τ : X.Ψ) (k : Fin r) : Continuous fun y : X.dom => sOf X y.1 τ k := by
  have hd := cont_dOf X τ k
  have hr : Continuous fun y : X.dom => Real.sqrt |(dOf X y.1 τ k).re| :=
    (Complex.continuous_re.comp hd).abs.sqrt
  have hne : ∀ y : X.dom, Real.sqrt |(dOf X y.1 τ k).re| ≠ 0 := fun y =>
    (Real.sqrt_pos.mpr (abs_re_pos X y.2 τ k)).ne'
  exact Complex.continuous_ofReal.comp (hr.inv₀ hne)
end ReciprocityTheory.ChartRestriction.G.AR.Up.FM
