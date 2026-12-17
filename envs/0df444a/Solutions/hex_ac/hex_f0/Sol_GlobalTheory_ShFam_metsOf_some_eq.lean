-- Prove2me | solution 1 for GlobalTheory.ShFam.metsOf_some_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T23:40:08.618355+00:00
-- url     : https://prove2.me/submissions/57572158-5b33-42c3-962e-15e0dfcf9809

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HodgeGramEqRiemann
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Theorems.hex_f4.hex_ec.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_wt_eq_zero
import Theorems.hex_a7.hex_5b.Thm_GlobalTheory_ArcPull_IsFibreIso_base
import Theorems.hex_f4.hex_4e.Thm_GlobalTheory_ShFam_EigMet_interp_gram_zero
import Theorems.hex_ae.hex_92.Thm_GlobalTheory_ShFam_FlagCpt_met_congr
import Theorems.hex_03.hex_b3.Thm_GlobalTheory_ZH_FibTorus_wt_eq_zero
import Theorems.hex_1a.hex_f9.Thm_GlobalTheory_ZJ_TestNorm_IsLift_base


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet GlobalTheory.GradedNorm
open GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.ProjVar.Var GlobalTheory.ShFam.Pad
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.ArcQ GlobalTheory.TrueGeo GlobalTheory.TrueCx
open scoped ContDiff
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {s : FinalTheorems S κ}
variable (x : ToroidalCompactificationData s) (Φ : s.Flag)
variable (k : s.Comp) (R : Option ℝ) (σ : D.what₂.LL →+* ℂ) (n n' : Letter S.Dw → ℤ)
variable {x Φ k σ n} {p : Pts (Φ.C k).Y σ}
namespace GlobalTheory.ShFam
theorem _root_.solution {R : ℝ} (hR : 2 ≤ R) (h : (Φ.C k).π (base p) ∈ genBd s.T.Z ∨ R ^ 3 ≤ rFlag x Φ k σ p)
    (a : (Φ.C k).Y.Fnˣ) : Met.h (metsOf x Φ k (some R) σ n) a p = Met.h (refMet x Φ k σ n) a p :=
  FlagCpt.met_congr (x.eigMetAt _ (some R)) n (G' := x.eigMet _)
    (fun g _ => EigMet.interp_gram_zero (hs := x.wt_mem R) g (x.wt_eq_zero hR h)) a
end GlobalTheory.ShFam
