-- Prove2me | solution 1 for PositivityTheory.HtPt.Weilfun.exists_gen_of_subsingleton
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T23:40:29.268368+00:00
-- url     : https://prove2.me/submissions/46710e0a-09b4-4eb1-a06f-8699aeb2da17

import Mathlib
import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_72.hex_1c.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_WeilfunCore
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
import Theorems.hex_78.hex_44.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_exists_chart
import Theorems.hex_41.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_gm_res
import Theorems.hex_46.hex_32.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_of_gm
import Theorems.hex_bd.hex_47.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_trF_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Weilfun
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Scheme.{0}} {G : Over S} [GrpObj G] [IsCommMonObj G] {L : RigLB G}
namespace PositivityTheory.HtPt.Weilfun
theorem _root_.solution {X Y : Scheme.{0}} [Subsingleton Y] {M : LB X} (hM : M.IsLB) {K : Type} [Fintype K]
    (φ : K → (Y ⟶ X)) (ε : K → ℤ) (y₀ : Y) : ∃ t : LB.Gen (LB.LinComb M φ ε), t.IsGen := by
  choose j₀ hj₀ using fun k => exists_chart hM (φ k y₀)
  have m : ∀ y : Y, y ∈ LB.wchart M φ j₀ := fun y => by
    rw [Subsingleton.elim y y₀]; exact Set.mem_iInter.2 hj₀
  have le : ∀ j, LB.wchart M φ j ≤ LB.wchart M φ j ⊓ LB.wchart M φ j₀ := fun j => le_inf le_rfl fun y _ => m y
  refine ⟨⟨fun j => res (le j) ((LB.LinComb M φ ε).g j j₀)⟩, isGen_of_gm _ fun y j j' hj hj' => ?_⟩
  have v : ∀ j, y ∈ LB.wchart M φ j → gm (𝟙 Y) y (LB.wchart M φ j) (res (le j) ((LB.LinComb M φ ε).g j j₀)) =
      trF φ ε (𝟙 Y) y j j₀ := fun j hj => (gm_res (𝟙 Y) y (le j) hj _).trans (gm_linComb M φ ε (𝟙 Y) y j j₀ hj (m y))
  exact (v j hj).trans ((trF_trans hM φ ε (𝟙 Y) y hj hj' (m y)).symm.trans (congrArg _ (v j' hj').symm))
end PositivityTheory.HtPt.Weilfun
