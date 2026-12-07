-- Prove2me | solution 1 for GlobalTheory.ProjVar.jac_coord
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-07T18:28:16.575488+00:00
-- url     : https://prove2.me/submissions/a04b9ff5-847c-4f4d-bde5-4b9d3774bf6b

import Mathlib
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Theorems.hex_be.hex_21.Thm_GlobalTheory_ProjVar_Var_fval_one
import Theorems.hex_72.hex_63.Thm_GlobalTheory_AlgChart_transDet_self
import Theorems.hex_c6.hex_05.Thm_GlobalTheory_ProjVar_Var_mem_ptsIn_iff
import Theorems.hex_f3.hex_ca.Thm_GlobalTheory_ProjVar_Var_val_cx_fnOf
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open GlobalTheory GlobalTheory.ProjVar
open Var
variable (F : Type) [Field F] (σ : F →+* ℂ) (n : ℕ)
namespace GlobalTheory.ProjVar
theorem _root_.solution {Y : Var F} (c : AlgChart Y.str σ Y.dim) {y : Y.pts σ} (hy : y ∈ c.e.source)
    (h : genericPoint Y.X ∈ c.U) : Var.jac c 1 (fun i => Y.cx σ (fnOf c.U h (c.x i))) y = 1 := by
  rw [Var.jac, ← c.transDet_self hy, transDet]
  refine congrArg _ (EventuallyEq.fderiv_eq (eventually_of_mem
    (c.e.open_target.mem_nhds (c.e.map_source hy)) fun v hv => ?_))
  ext i
  have hv' := c.e.map_target hv
  exact ((fval_one _ _).trans (val_cx_fnOf (mem_ptsIn_iff.1 (c.source_subset hv')) h _)).trans
    (c.apply_eq _ hv' i).symm
end GlobalTheory.ProjVar
