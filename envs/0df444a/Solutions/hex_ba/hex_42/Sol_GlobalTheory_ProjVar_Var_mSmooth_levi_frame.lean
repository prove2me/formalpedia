-- Prove2me | solution 1 for GlobalTheory.ProjVar.Var.mSmooth.levi_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-07T18:28:11.548742+00:00
-- url     : https://prove2.me/submissions/399a7096-685b-4e37-89d0-8b2cc277e62c

import Mathlib
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Theorems.hex_7e.hex_f2.Thm_GlobalTheory_DiffVanish_mono
import Theorems.hex_e3.hex_d7.Thm_GlobalTheory_ProjVar_Var_HasVal_add
import Theorems.hex_14.hex_fa.Thm_GlobalTheory_ProjVar_Var_holoOn_tv
import Theorems.hex_d8.hex_94.Thm_ReciprocityTheory_CA_ModDepthGE_mono
import Theorems.hex_2d.hex_43.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_add
import Theorems.hex_be.hex_bf.Thm_ReciprocityTheory_ChartRestriction_G_DVR_NuGe_mono
import Theorems.hex_58.hex_fc.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_add
import Theorems.hex_f5.hex_db.Thm_ReciprocityTheory_ChartRestriction_G_DVR_VGe_mono
import Theorems.hex_f4.hex_00.Thm_ReciprocityTheory_L2DbarEstimates_CkR_add
import Theorems.hex_b2.hex_8b.Thm_ReciprocityTheory_L2DbarEstimates_Ck_add
import Theorems.hex_27.hex_8f.Thm_ReciprocityTheory_L2DbarEstimates_Ck_mono
import Theorems.hex_ce.hex_c1.Thm_ReciprocityTheory_L2DbarEstimates_Holo_add
import Theorems.hex_39.hex_ee.Thm_ReciprocityTheory_L2DbarEstimates_SmoothR_add
import Theorems.hex_a1.hex_05.Thm_ReciprocityTheory_L2DbarEstimates_Smooth_add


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
namespace GlobalTheory.ProjVar.Var
namespace mSmooth
theorem _root_.solution (h : mSmooth Y σ Δ m) (hψ : (Y.an σ).SmoothOn univ ψ)
    {c : AlgChart Y.str σ Y.dim} {g g' : Y.Fnˣ} {y : Y.pts σ} (hy : y ∈ c.e.source)
    (hg : y ∈ eqnSet σ Δ g) (hg' : y ∈ eqnSet σ Δ g') (ξ : Fin Y.dim → ℂ) :
    c.levi (fun z => m.wt g' z + ψ z) y ξ = c.levi (fun z => m.wt g z + ψ z) y ξ :=
  AnRead.levi_eq_of_add_log (R := Y.an σ) (f := fun z => m.wt g z + ψ z)
    ((isOpen_eqnSet Δ g).inter (isOpen_eqnSet Δ g'))
    (fun j => ((h.2 g).mono (fun _ hz => ⟨trivial, hz.1⟩) j).add (hψ.mono (subset_univ _) j))
    (holoOn_tv Δ g g') (fun _ hz => tv_ne_zero hz.1 hz.2)
    (fun z hz => by rw [Met.wt_trans (h.1 trivial) hz.1 hz.2]; ring) hy ⟨hg, hg'⟩ ξ
end mSmooth
end GlobalTheory.ProjVar.Var
