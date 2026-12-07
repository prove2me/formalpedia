-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.mSmooth.mPsh_iff_semiPos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:44:58.15334+00:00
-- url     : https://prove2.me/submissions/d776f691-5c40-4662-8aea-302552ecfab1

import Mathlib
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Theorems.hex_a2.hex_ca.Thm_GlobalTheory_ProjVar_Var_mSmooth_mPsh_iff_levi
import Theorems.hex_ba.hex_42.Thm_GlobalTheory_ProjVar_Var_mSmooth_levi_frame
import Theorems.hex_a3.hex_39.Thm_GlobalTheory_ProjVar_Var_mSmooth_isSmooth_toWeight
import Theorems.hex_98.hex_c4.Thm_GlobalTheory_Weight_IsSmooth_addFn
import Theorems.hex_98.hex_e2.Thm_GlobalTheory_Weight_IsSmooth_levi_frame
import Theorems.hex_80.hex_8d.Thm_GlobalTheory_Weight_SemiPos_chart
import Theorems.hex_79.hex_7c.Thm_GlobalTheory_Weight_StrictPos_chart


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
open ReciprocityTheory.L2DbarEstimates ReciprocityTheory.L2DbarEstimates.Y
open MeasureTheory
open GlobalTheory.Points GlobalTheory.TopForm GlobalTheory.ChartGlue GlobalTheory.CechPic GlobalTheory.Cartier GlobalTheory.Cartier.CartierDiv GlobalTheory.CxPts
open scoped ContDiff
open GlobalTheory GlobalTheory.ProjVar
open GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ} {Δ : Y.Dv} {m : Met Y σ Δ} {ψ : Y.pts σ → ℝ}
variable {L : LB Y.X} {r : L.ι → Y.Fnˣ}
namespace GlobalTheory.ProjVar.Var
namespace mSmooth
theorem _root_.solution (h : mSmooth Y σ Δ m) (hψ : (Y.an σ).SmoothOn univ ψ)
    (hp : Presents Δ L r) :
    mPsh Y σ Δ m ψ ↔ ((m.toWeight h.posSet_eq hp).addFn ψ).SemiPos (Y.an σ) := by
  rw [h.mPsh_iff_levi hψ]
  refine ⟨fun H i c y hy ξ => H _ (r i) y hy.1 (ptsIn_subset_eqnSet hp i hy.2) ξ,
    fun H c g y hy hg ξ => ?_⟩
  have hi := mem_pick hp.isLB y
  rw [h.levi_frame hψ hy (ptsIn_subset_eqnSet hp _ hi) hg]
  exact H.chart ((h.isSmooth_toWeight hp).addFn hψ) hy hi ξ
end mSmooth
end GlobalTheory.ProjVar.Var
