-- Prove2me | solution 1 for GlobalTheory.ShFam.ToroidalCompactificationData.hodge_gram_lieFrame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T17:12:18.849363+00:00
-- url     : https://prove2.me/submissions/3f718e71-88d3-4e6d-a920-abf2dcd3a6ab

import Mathlib
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Definitions.hex_53.hex_40.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_MSmoothOfWeightIffIsCInf
import Definitions.hex_2d.hex_f7.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_HodgeGramEqRiemann
import Definitions.hex_fb.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsIsHodgeFrameIff
import Theorems.hex_b5.hex_4f.Thm_GlobalTheory_ShFam_ToroidalCompactificationData_hodge_gram
import Theorems.hex_4e.hex_1e.Thm_GlobalTheory_ShFam_FinalTheorems_xiAbs
import Theorems.hex_07.hex_e6.Thm_GlobalTheory_ShFam_isHodgeFrame_cxFrame
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf
import Theorems.hex_57.hex_6b.Thm_ReciprocityTheory_MultiplicativeHeights_Closed_gram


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
open GlobalTheory.ShFam.ToroidalCompactificationData
variable (x : ToroidalCompactificationData s) (σ : κ.c.F →+* ℂ)
variable {σ} {y : CxPts (genStr s.T.Z) σ}
namespace GlobalTheory.ShFam.ToroidalCompactificationData
theorem _root_.solution (L : CmList A) (k : s.Comp) {f : (s.fd k).dom} (hf : IsOrth (s.fd k) f.1) (t : D.what₂.Tau)
    (τ : D.host.E →+* ℂ) : (x.hodge κ.σ₀).gram (s.framePt k f) (s.lieFrame k f) τ =
      (hodgeC (s.fd k) (s.lab L k) t : ℂ) • 1 := by
  rw [x.hodge_gram (f := s.lieFrame k f) (isHodgeFrame_cxFrame κ.good_σ₀ hf), EigFrame.co_self, conjTranspose_one,
    Matrix.mul_one, hodgeC, Data.c, s.xiAbs, mul_left_comm, _root_.mul_assoc]
end GlobalTheory.ShFam.ToroidalCompactificationData
