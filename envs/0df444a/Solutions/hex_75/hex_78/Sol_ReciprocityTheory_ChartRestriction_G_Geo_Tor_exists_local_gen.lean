-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Geo.Tor.exists_local_gen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T09:05:12.600201+00:00
-- url     : https://prove2.me/submissions/49ca239a-e55a-49d8-9fd1-fbac62e56c30

import Definitions.hex_58.hex_10.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_VtUniq
import Definitions.hex_38.hex_6c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfTrivial
import Definitions.hex_cd.hex_8f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_WeilRos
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
noncomputable section
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.DVR
namespace ReciprocityTheory.ChartRestriction.G.Geo.Tor
theorem _root_.solution {X Y : Scheme.{0}} {M : LB X} (hM : M.IsLB) {K : Type} [Fintype K] (φ : K → (Y ⟶ X)) (ε : K → ℤ)
    (y : Y) : ∃ V : Y.Opens, y ∈ V ∧ ∃ t : LB.Gen (LB.LinComb M (fun k => V.ι ≫ φ k) ε), t.IsGen := by
  choose j₀ hj using fun k => exists_chart hM (φ k y)
  refine ⟨LB.wchart M φ j₀, Set.mem_iInter.2 hj, ?_⟩
  have all : ∀ w : (LB.wchart M φ j₀).toScheme, w ∈ LB.wchart M (fun k => (LB.wchart M φ j₀).ι ≫ φ k) j₀ := fun w =>
    Set.mem_iInter.2 fun k => Set.mem_iInter.1 w.2 k
  have le : ∀ j, LB.wchart M (fun k => (LB.wchart M φ j₀).ι ≫ φ k) j ≤ LB.wchart M (fun k => (LB.wchart M φ j₀).ι ≫ φ k) j ⊓
      LB.wchart M (fun k => (LB.wchart M φ j₀).ι ≫ φ k) j₀ := fun j w hw => ⟨hw, all w⟩
  refine ⟨⟨fun j => res (le j) ((LB.LinComb M (fun k => (LB.wchart M φ j₀).ι ≫ φ k) ε).g j j₀)⟩,
    isGen_of_gm _ fun w j j' h h' => ?_⟩
  exact ((gm_res _ w (le j) h _).trans (gm_linComb M _ ε (𝟙 _) w j j₀ h (all w))).trans
    ((trF_trans hM _ ε (𝟙 _) w h h' (all w)).symm.trans (congrArg _
      ((gm_res _ w (le j') h' _).trans (gm_linComb M _ ε (𝟙 _) w j' j₀ h' (all w))).symm))
end ReciprocityTheory.ChartRestriction.G.Geo.Tor
