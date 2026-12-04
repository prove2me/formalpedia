-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.holoOn_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T16:05:02.866733+00:00
-- url     : https://prove2.me/submissions/6431bba2-5b5c-4681-97e8-8f42de5843b8

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Theorems.hex_06.hex_3f.Thm_GlobalTheory_ProjVar_Var_RegC_exists_nhds
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono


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
open CategoryTheory AlgebraicGeometry TopologicalSpace Set Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.FlatBC (algX)
open ReciprocityTheory.L2DbarEstimates (V)
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped TensorProduct
open GlobalTheory GlobalTheory.ProjVar
variable {F : Type} [Field F]
open GlobalTheory.ProjVar.Var
variable (Y : Var F) (σ : F →+* ℂ)
variable {Y σ}
variable {y : Y.pts σ} {f f' : Y.FnC σ} {c c' : ℂ}
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution (f : Y.FnC σ) : (Y.an σ).HoloOn (regSet f) fun z => val z f := by
  choose N hN hyN hNs hNh using fun z : regSet f => (show RegC z.1 f from z.2).exists_nhds
  exact AnRead.holoOn_of_cover (R := Y.an σ) hN (fun z hz => ⟨⟨z, hz⟩, hyN ⟨z, hz⟩⟩)
    fun j => (hNh j).mono Set.inter_subset_right
end GlobalTheory.ProjVar.Var
