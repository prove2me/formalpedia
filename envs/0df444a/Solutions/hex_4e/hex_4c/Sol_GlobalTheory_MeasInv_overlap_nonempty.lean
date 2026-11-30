-- Prove2me | solution 1 for GlobalTheory.MeasInv.overlap_nonempty
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T02:48:36.151517+00:00
-- url     : https://prove2.me/submissions/65f654ad-be56-4393-82f3-534194ab5934

import Mathlib
import Definitions.hex_82.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_WeightFunctionOnFrames
import Definitions.hex_24.hex_3f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_LUStatementPf
import Definitions.hex_02.hex_24.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetPf
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Definitions.hex_94.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfC
import Definitions.hex_17.hex_c0.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OntoStatementPfD
import Definitions.hex_d8.hex_14.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_InterpStatementPfH
import Definitions.hex_bd.hex_51.Def_ReciprocityTheory_L2DbarEstimates_LeviForms_CovDet
import Definitions.hex_ec.hex_50.Def_Development_AbelianVarietyTheory_Proofs_TorusHaarMeasure_ChangeDifferentiableOn
import Theorems.hex_de.hex_11.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_cell_of_rmul
import Theorems.hex_64.hex_ed.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_cpt_cell
import Theorems.hex_51.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_ExtFPf_isOpen_cell
import Theorems.hex_6f.hex_6f.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_IW_zero_mem_OmF
import Theorems.hex_1e.hex_15.Thm_ReciprocityTheory_L2DbarEstimates_split


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MeasInv
open NumberField ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
  MeasureTheory Topology ReciprocityTheory.ChartRestriction.G.AR.Up.ExtFPf
open scoped ContDiff ENNReal Matrix
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable {x0 x1 : Frame X.Ψ r}
namespace GlobalTheory.MeasInv
theorem _root_.solution (h0 : IsOrth X x0) (D0 : LUData X x0) (D1 : LUData X x1) :
    ∃ z ∈ OmF X x0, D1.Δ (cpt X x0 z) ≠ 0 := by
  have hz0 := IW.zero_mem_OmF X x0 h0
  have hc : cpt X x0 0 ∈ cell D0 := ⟨hz0, (cpt_cell D0 hz0).1⟩
  obtain ⟨ε, hε, hB⟩ := Metric.isOpen_iff.1 (isOpen_cell D0) _ hc
  obtain ⟨y, hy, hy1⟩ := D1.dense _ hz0 ε hε
  obtain ⟨hyd, hy0⟩ := hB hy
  obtain ⟨hz, hb, he⟩ := D0.split y hyd hy0
  exact ⟨_, hz, cell_of_rmul D1 hz hb (he ▸ hy1)⟩
end GlobalTheory.MeasInv
