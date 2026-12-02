-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Inter_pullbackDensity_holds_proof_545ce4549c23
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T18:14:01.274416+00:00
-- url     : https://prove2.me/submissions/160fcd19-c993-485f-9556-5a03216f353b

import Mathlib
import Definitions.hex_b2.hex_84.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterBridge
import Definitions.hex_ab.hex_cc.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PullWMemFibre
import Definitions.hex_34.hex_c6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_ExistsSheetPullW
import Theorems.hex_c5.hex_a6.Thm_P2M_GroundTheory_Heights__Heights_Inter_pullbackDensity_holds_exists_sheet_pullW_2b8b9c4e55d0
import Theorems.hex_cd.hex_3b.Thm_ReciprocityTheory_ChartRestriction_G_Geo_sheetIndep


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Inter
open MvPolynomial MeasureTheory ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4 ReciprocityTheory.AnForm.M
  Topology Filter
namespace GroundTheory.Heights₂.Heights.Inter
namespace pullbackDensity_holds
theorem _root_.solution : pullbackDensity_holds.Statement := by
  intro K _ ι _ K' _ ι' _ κ v P' J' n R Ψ L L' A A' s hv _hP' hP hΨ hL hLL' hA hAA' hs
  filter_upwards [sheetIndep K ι (imageZ v P') n Ψ L A s hP hΨ hL hA hs] with y hind
  intro x hx
  obtain ⟨γ, hγ, hval⟩ := pullbackDensity_holds.exists_sheet_pullW R Ψ hv hP L L' A A' s hL hLL' hAA' hs x hx.2
  rw [show pullQ R v Ψ x = y from hx.1] at hγ hval
  unfold sheetDensity
  rw [dif_pos ⟨γ, hγ⟩]
  exact ((hind _ _ _ (Exists.choose_spec
    (⟨γ, hγ⟩ : ∃ γ, IsSheet (imageZ v P') Ψ y (pullW R v Ψ x) γ)) hγ).trans hval).symm
end pullbackDensity_holds
end GroundTheory.Heights₂.Heights.Inter
