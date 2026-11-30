-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.Out.CubePf.cubePull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:28:28.467181+00:00
-- url     : https://prove2.me/submissions/ee8fafde-ced8-41b6-b13b-4e1876584b5e

import Definitions.hex_ab.hex_9b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_Transfer
import Definitions.hex_2b.hex_67.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubeFaceMiddleProjProd
import Definitions.hex_e5.hex_2a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_SubAddEqZeroOfEqAdd
import Definitions.hex_93.hex_16.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_GeneratorPullback_PullAlong
import Definitions.hex_59.hex_0e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SemiabelianSchemes_PrecompleteBases_PsbLb
import Definitions.hex_ef.hex_4c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniformBaseChange_Transport
import Definitions.hex_20.hex_61.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_CubePullbacks_CubePull
import Theorems.hex_0d.hex_65.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_idIsoL_isGen
import Theorems.hex_e4.hex_ef.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_thetaPull_eq
import Theorems.hex_7b.hex_a0.Thm_ReciprocityTheory_ChartRestriction_G_Out_CubePf_sym_pull
import Theorems.hex_9d.hex_55.Thm_ReciprocityTheory_ChartRestriction_G_Out_LBxP_isGen_pullAlong
import Theorems.hex_a9.hex_70.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isLB_pull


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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Out.CubePf
open Semi
namespace ReciprocityTheory.ChartRestriction.G.Out.CubePf
theorem _root_.solution : CubePullSt := by
  intro S S' G G' _ _ _ _ m L c
  have hL : (L.L.pull m.F).IsLB := LB.isLB_pull L.isLB m.F
  have hr : (m.rigPull L.L L.rig).IsGen :=
    LBxP.isGen_pullAlong L.L m.F m.e (fun _ : PUnit => eSec G) (fun _ => 1) (fun _ => eSec G')
      (fun _ => m.e_comm) L.rig L.rigGen
  refine ⟨hL, hr, ⟨cubical m L c hL hr, ?_⟩, sym_pull m L hL hr⟩
  refine ⟨idIsoL _, idIsoL_isGen hL, fun p => hr p.1 p.2, ?_⟩
  rw [thetaPull_eq]
  exact fun p => (cubical m L c hL hr).isGen p.1 p.2
end ReciprocityTheory.ChartRestriction.G.Out.CubePf
