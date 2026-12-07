-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.jac_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T18:30:03.70884+00:00
-- url     : https://prove2.me/submissions/61405ddf-277a-4056-8c56-b89a06989650

import Mathlib
import Definitions.hex_52.hex_65.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_T2SpaceComplexPointsOfProjVariety
import Definitions.hex_31.hex_9b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsClosedImmersionGenericPoint
import Definitions.hex_a9.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SurjectiveOfComplexPointsLiftOfUniversallyClosed
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Theorems.hex_14.hex_fa.Thm_GlobalTheory_ProjVar_Var_holoOn_tv
import Theorems.hex_1d.hex_7b.Thm_GlobalTheory_ProjVar_Var_differentiableAt_fval
import Theorems.hex_03.hex_70.Thm_GlobalTheory_Cartier_IsDivOfForm_smul
import Theorems.hex_39.hex_b7.Thm_GlobalTheory_ProjVar_Var_HasVal_smul
import Theorems.hex_d3.hex_07.Thm_ReciprocityTheory_AnForm_R_WData_trans
import Theorems.hex_da.hex_97.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_smul
import Theorems.hex_86.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_smul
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
open GlobalTheory GlobalTheory.ProjVar GlobalTheory.ProjVar.Var
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ} {Δ Δ' : Y.Dv} {g g' : Y.Fnˣ}
  {y : Y.pts σ} {f f' : Y.FnC σ}
open Met
variable {m : Met Y σ Δ} {m' : Met Y σ Δ'}
variable {s : Fin Y.dim → Y.FnC σ} {c c' : AlgChart Y.str σ Y.dim}
namespace GlobalTheory.ProjVar.Var
theorem _root_.solution (hc : y ∈ c.e.source) (hg : y ∈ eqnSet σ Δ g) (hg' : y ∈ eqnSet σ Δ g')
    (hs : ∀ i, SecZero Δ (s i) y) : jac c g' s y = tv g g' y ^ Y.dim * jac c g s y := by
  have hS := (isOpen_eqnSet (σ := σ) Δ g).inter (isOpen_eqnSet Δ g')
  have hn := (isOpen_over c.e hS).mem_nhds (mem_over c.e hc ⟨hg, hg'⟩)
  have h₁ := (((holoOn_tv Δ g g').chart hS c).differentiableAt hn).hasFDerivAt.smul
    (differentiableAt_fval hc hg fun i => ((secZero_iff hg).1 (hs i)).1).hasFDerivAt
  have h0 : (WithLp.toLp 2 fun i => fval g (s i) (c.e.symm (c.e y)) : V Y.dim) = 0 := by
    ext i; rw [c.e.left_inv hc]; exact ((secZero_iff hg).1 (hs i)).2
  rw [h0, ContinuousLinearMap.smulRight_zero, add_zero, Function.comp_apply, c.e.left_inv hc] at h₁
  rw [jac, (h₁.congr_of_eventuallyEq (eventually_of_mem hn fun v hv => by
    ext i; exact fval_trans hv.2.1 hv.2.2 _)).fderiv]
  exact (LinearMap.det_smul _ _).trans (by rw [finrank_euclideanSpace_fin]; rfl)
end GlobalTheory.ProjVar.Var
