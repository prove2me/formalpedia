-- Prove2me | solution 1 for GlobalTheory.ShFam.CombCurv.levi_const
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T02:34:30.848423+00:00
-- url     : https://prove2.me/submissions/5f62fd05-ff6c-4f0d-a585-60df0bb4d2c1

import Mathlib
import Definitions.hex_14.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MemSupportBDIff
import Definitions.hex_6d.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CombSmoothCurv
import Theorems.hex_d8.hex_5a.Thm_GlobalTheory_LiftsToSymplectic_levi
import Theorems.hex_fe.hex_46.Thm_ReciprocityTheory_L2DbarEstimates_Y_cmpb_leviV_const


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits NumberField IsDedekindDomain Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj Formalism.L2.Geo
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4O GlobalTheory.ChernReg
open scoped TensorProduct ContDiff
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.CombCurv
open ReciprocityTheory.L2DbarEstimates
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ}
variable {ι : Type} [Fintype ι]
namespace GlobalTheory.ShFam.CombCurv
theorem _root_.solution (c : AlgChart Y.str σ Y.dim) (a : ℝ) (y : Pts Y σ) (ξ : Fin Y.dim → ℂ) :
    c.levi (fun _ => a) y ξ = 0 := by
  rw [AlgChart.levi, ReciprocityTheory.L2DbarEstimates.Y.cmpb_leviV_const, Complex.zero_re]
end GlobalTheory.ShFam.CombCurv
