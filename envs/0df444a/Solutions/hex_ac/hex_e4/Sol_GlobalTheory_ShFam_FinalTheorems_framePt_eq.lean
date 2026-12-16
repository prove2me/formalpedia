-- Prove2me | solution 1 for GlobalTheory.ShFam.FinalTheorems.framePt_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T17:24:50.594518+00:00
-- url     : https://prove2.me/submissions/5babe8bb-4921-412f-878c-f5310b1e3787

import Mathlib
import Definitions.hex_61.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormsOver
import Definitions.hex_18.hex_ae.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalBoundaryMetricData
import Definitions.hex_9e.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMoebZero
import Definitions.hex_d7.hex_73.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PtEqOfPtOfFrameEq
import Definitions.hex_c5.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ToroidalCompactificationData
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_1f.hex_d2.Thm_GlobalTheory_ShFam_cxPt_congr
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_af.hex_8d.Thm_GlobalTheory_TrueCx_PointWell_pt_eq_of_ptOfFrame_eq
import Theorems.hex_2f.hex_51.Thm_P2M_Formalism_L2_Pj_Core_good____3631603990cf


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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open TopologicalSpace Matrix
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections Formalism.BasicNotions Formalism.L2.Pj GlobalTheory.CxPts GlobalTheory.Toroidal GlobalTheory.LieMet
open scoped ComplexOrder
open GlobalTheory GlobalTheory.ShFam
attribute [local instance] Over.cartesianMonoidalCategory
open ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up Formalism.DegreeFormula Formalism.MJ GlobalTheory.HodgeDomain GlobalTheory.TrueCx
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A}
open GlobalTheory.ShFam.FinalTheorems
variable (s : FinalTheorems S κ) (L : CmList A) (k : s.Comp)
namespace GlobalTheory.ShFam.FinalTheorems
theorem _root_.solution {f f' : (s.fd k).dom} {g : D.what₂.Tau → GL (Fin j ⊕ Fin (N - j)) ℂ}
    (hg : g ∈ gammaU (s.fd k) s.j_le (s.lab L k))
    (h : moebI g (s.zOf L k f) = s.zOf L k f') : s.framePt k f = s.framePt k f' :=
  cxPt_congr (PointWell.pt_eq_of_ptOfFrame_eq _ _ _ _ _ _ _ N j _ s.isUnf S.p_eq _ (lt_of_lt_of_le two_pos S.two_le) L.ψ
    (invariantB _ _ (first_index_eq_of_unfolded _ s.isUnf S.p_eq) _) (fun _ _ => 1) κ.good_σ₀ k k f f'
    (congrArg (Sigma.mk k) (Quot.sound ⟨g, hg, h⟩)))
end GlobalTheory.ShFam.FinalTheorems
