-- Prove2me | solution 1 for GlobalTheory.ProjVar.continuousOn_fderiv_fderiv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-07T18:29:43.825752+00:00
-- url     : https://prove2.me/submissions/80d28c90-309f-46cc-af34-2a3221158519

import Mathlib
import Definitions.hex_75.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemEqnSetOmegaCoeff
import Definitions.hex_ce.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StrictPosOfExists
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Theorems.hex_14.hex_9f.Thm_GlobalTheory_ProjVar_contDiffOn_fderiv_apply
import Theorems.hex_26.hex_c8.Thm_GlobalTheory_ProjVar_fderiv_fderiv_apply
import Theorems.hex_44.hex_9f.Thm_GlobalTheory_ProjVar_PosCurrent_congr
import Theorems.hex_a2.hex_aa.Thm_GlobalTheory_ProjVar_Var_mPsh_congr
import Theorems.hex_ba.hex_22.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_congr
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_61.hex_6c.Thm_ReciprocityTheory_L2DbarEstimates_LogPshAt_congr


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
variable {D : ℕ} {O : Set (V D)} {u χ : V D → ℝ}
namespace GlobalTheory.ProjVar
theorem _root_.solution (hO : IsOpen O) (hu : ContDiffOn ℝ 2 u O) (a : V D) :
    ContinuousOn (fun v => fderiv ℝ (fderiv ℝ u) v a a) O :=
  (contDiffOn_fderiv_apply hO (n := 0) (contDiffOn_fderiv_apply hO (n := 1) hu a) a).continuousOn.congr
    fun _ hv => (fderiv_fderiv_apply (hu.contDiffAt (hO.mem_nhds hv)) a).symm
end GlobalTheory.ProjVar
