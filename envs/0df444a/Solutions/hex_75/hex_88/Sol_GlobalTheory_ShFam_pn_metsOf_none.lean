-- Prove2me | solution 1 for GlobalTheory.ShFam.pn_metsOf_none
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T01:38:27.469846+00:00
-- url     : https://prove2.me/submissions/daf87763-0b78-432f-9cd4-4232f5276fc4

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HodgeGramEqRiemann
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Theorems.hex_b5.hex_4f.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_hodge_gram
import Theorems.hex_d2.hex_2b.Thm_GlobalTheory_ShFam_pn_metsOf
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_FiniteCoh_pi
import Theorems.hex_dd.hex_f6.Thm_GlobalTheory_GradedNorm_grSq_diagonal
import Theorems.hex_3f.hex_9c.Thm_GlobalTheory_IsGradedMap_pi
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine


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
theorem _root_.solution {g : (Φ.C k).FrameAt p} (hg : IsHodgeFrame s.U _ g) {f : (Φ.C k).Y.Fn} {a : ℂ}
    (h : IsCoord (Φ.C k) p.1 g n f a) :
    (cxSt D.what₂.LL).pn _ σ _ (metsOf x Φ k none σ n) ((cxSt D.what₂.LL).cx _ σ f) p =
      ‖a‖ ^ 2 * ∏ z : Letter S.Dw, (2 * Real.pi * xiR D) ^ n z := by
  rw [pn_metsOf none h]
  refine congrArg _ (Finset.prod_congr rfl fun z _ => congrArg (· ^ n z) ?_)
  rw [ToroidalCompactificationData.eigMetAt, x.hodge_gram hg, EigFrame.co_self, conjTranspose_one, Matrix.mul_one, smul_one_eq_diagonal,
    grSq_diagonal fun _ => (mul_pos Real.two_pi_pos (xiR_pos D)).ne']
end GlobalTheory.ShFam
