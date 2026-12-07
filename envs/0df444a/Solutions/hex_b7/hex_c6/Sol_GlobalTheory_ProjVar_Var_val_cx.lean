-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.val_cx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-07T18:26:04.95649+00:00
-- url     : https://prove2.me/submissions/f7ab6fbb-5d6b-4eb4-83c4-f701c742cdb2

import Mathlib
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Theorems.hex_c6.hex_05.Thm_GlobalTheory_ProjVar_Var_mem_ptsIn_iff
import Theorems.hex_45.hex_e5.Thm_GlobalTheory_ProjVar_Var_regC_cx_iff
import Theorems.hex_f3.hex_ca.Thm_GlobalTheory_ProjVar_Var_val_cx_fnOf
import Theorems.hex_76.hex_7b.Thm_GlobalTheory_ProjVar_Var_val_of_not_regC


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
open ReciprocityTheory.L2DbarEstimates (V leviV)
open MeasureTheory
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped ContDiff
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ} {Δ Δ' : Y.Dv} {g g' : Y.Fnˣ}
  {y : Y.pts σ} {f f' : Y.FnC σ}
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution (a : Y.Fn) (y : Y.pts σ) : val y (Y.cx σ a) = ratVal a y := by
  by_cases h : RegAt (base y) a
  · obtain ⟨U, hU, a, rfl⟩ := h.exists_fnOf
    rw [val_cx_fnOf hU, ratVal_fnOf (mem_ptsIn_iff.2 hU)]
  · rw [val_of_not_regC (mt regC_cx_iff.1 h)]; rw [ratVal, dif_neg (show ¬ RegAt (under y) a from h)]
end GlobalTheory.ProjVar.Var
