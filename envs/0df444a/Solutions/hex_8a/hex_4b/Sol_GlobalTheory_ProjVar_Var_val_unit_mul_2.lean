-- Prove2me | solution 2 for GlobalTheory.ProjVar.Var.val_unit_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-07T18:22:16.015433+00:00
-- url     : https://prove2.me/submissions/2d360fc9-7ad5-43c0-a8bd-a4fa00a4da17

import Mathlib
import Definitions.hex_73.hex_05.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_82.hex_28.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecondCountableTopologyOfIsProjOver
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Theorems.hex_76.hex_7b.Thm_GlobalTheory_ProjVar_Var_val_of_not_regC
import Theorems.hex_cf.hex_e0.Thm_GlobalTheory_ProjVar_Var_regC_of_val_ne_zero
import Theorems.hex_00.hex_53.Thm_GlobalTheory_ProjVar_Var_regC_mul_iff
import Theorems.hex_a1.hex_49.Thm_GlobalTheory_ProjVar_Var_val_mul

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
theorem _root_.solution {u : Y.FnC σ} (hu : val y u ≠ 0) (f : Y.FnC σ) :
    val y (u * f) = val y u * val y f := by
  by_cases hf : RegC y f
  · exact val_mul (regC_of_val_ne_zero hu) hf
  · rw [val_of_not_regC hf, mul_zero]
    exact val_of_not_regC fun h => hf ((regC_mul_iff hu).1 h)
end GlobalTheory.ProjVar.Var
