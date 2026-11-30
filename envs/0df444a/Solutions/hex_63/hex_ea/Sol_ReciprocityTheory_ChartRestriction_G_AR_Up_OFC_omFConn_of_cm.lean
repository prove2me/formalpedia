-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.AR.Up.OFC.omFConn_of_cm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T07:31:45.033818+00:00
-- url     : https://prove2.me/submissions/e95ce453-4516-459e-ab85-a767c4c243e3

import Definitions.hex_06.hex_0d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_ExhaustFStatementPfE
import Definitions.hex_ba.hex_33.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_FundSetMeasStatement
import Definitions.hex_10.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ArakelovVolumes_UpperBounds_OmFConnPf
import Theorems.hex_d5.hex_7e.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OFC_S1_mem_OmF
import Theorems.hex_1b.hex_d1.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OFC_radialRetraction_mem_chart
import Theorems.hex_1c.hex_df.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OFC_continuous_linearScaling
import Theorems.hex_ce.hex_d7.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OFC_continuous_radialRetraction
import Theorems.hex_1b.hex_33.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OFC_linearScaling_zero_eq_retraction
import Theorems.hex_b3.hex_d9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OFC_radialRetraction_at_zero
import Theorems.hex_2e.hex_a9.Thm_ReciprocityTheory_ChartRestriction_G_AR_Up_OFC_linearScaling_at_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.AR ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.ChartRestriction.G.AR.Up.OFC
open NumberField Complex Matrix Topology ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up ReciprocityTheory.L2DbarEstimates
open scoped ComplexOrder
namespace ReciprocityTheory.ChartRestriction.G.AR.Up.OFC
theorem _root_.solution {E : Type} [Field E] [NumberField E] [IsCMField E] : OmFConnStatement (E := E) := by
  intro r X x0 ho
  refine isPreconnected_of_forall 0 fun y hy => ?_
  refine ⟨(fun t => S2 X t y) '' Set.Icc 0 1 ∪ (fun t => S1 X t y) '' Set.Icc 0 1, ?_, ?_, ?_, ?_⟩
  · rintro w (⟨t, -, rfl⟩ | ⟨t, ⟨ht0, ht1⟩, rfl⟩)
    · exact radialRetraction_mem_chart X x0 ho y t
    · exact S1_mem_OmF X x0 ho hy ht0 ht1
  · exact Or.inl ⟨0, ⟨le_rfl, zero_le_one⟩, radialRetraction_at_zero X y⟩
  · exact Or.inr ⟨1, ⟨zero_le_one, le_rfl⟩, linearScaling_at_one X y⟩
  · refine IsPreconnected.union (S2 X 1 y) ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
      ⟨0, ⟨le_rfl, zero_le_one⟩, linearScaling_zero_eq_retraction X y⟩ ?_ ?_
    · exact isPreconnected_Icc.image _ (continuous_radialRetraction X y).continuousOn
    · exact isPreconnected_Icc.image _ (continuous_linearScaling X y).continuousOn
end ReciprocityTheory.ChartRestriction.G.AR.Up.OFC
