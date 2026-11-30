-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.slope_bound_of_conditions_for_frames
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:06:59.605128+00:00
-- url     : https://prove2.me/submissions/27f7650a-d33a-439d-a70e-ec7b5b784d21

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_76.hex_50.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_IndefiniteTreeX
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_ab.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundSingleLiftOfDefinitions
import Theorems.hex_d1.hex_38.Thm_Formalism_L2_Indef_Tree_slope_bound_of_conditions
import Theorems.hex_f7.hex_27.Thm_Formalism_L2_Indef_IndefRows_D_pos
import Theorems.hex_d8.hex_c9.Thm_Formalism_L2_Indef_IndefRows_dW_eq
import Theorems.hex_58.hex_e9.Thm_P2M_Formalism_L2_Indef_Examples__one_wf_bae69f86be42
import Theorems.hex_d3.hex_68.Thm_P2M_Formalism_L2_Indef_Examples__two_wf_0e62dc323dfc


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Finset Module NumberField Formalism.HN
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Indef Formalism.L2.Indef.Tree
attribute [instance] SlopeBoundParameters.fPl SlopeBoundParameters.dimNeZero
attribute [instance] SlopeBoundLiftData.fι SlopeBoundLiftData.nι
namespace Formalism.L2.Indef.Tree
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K] {Bs : DefBase K}
    {Df : DefSide Bs} (Ca Cb Cf Cc C1 Cm Cn : ℝ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCf : 0 ≤ Cf) (hCc : 0 ≤ Cc)
    (hC1 : 0 ≤ C1) (hCm : 0 ≤ Cm) (S : IndefRows Df) (wf : Df.WF) (Zs : IndefScale Bs) (CH : ℝ) (P : SlopeBoundParameters)
    (F : Bs.J → SlopeBoundLiftData K P)
    (XWr : ∀ j, InfinitePlace K → Matrix (Fin (S.toIndefData.dW j)) (Fin (S.toIndefData.dW j)) ℂ)
    (hKL : LeafKL P) (hCN : LeafCN P) (hFE : LeafFE P) (hDi : LeafDiff P) (hNo : LeafNorm P)
    (hPg : PageParams P) (hFa : ∀ j, FacParams Cf (F j)) (hDF : ∀ j, LeafDegFlat Cc (F j))
    (hEx : ∀ j, LeafExport Cf (F j)) (hCu : ∀ j, LeafCut (F j)) (hSB : ∀ j, LeafShareBad (F j))
    (hBR : ∀ j, LeafBadRows (F j)) (hMN : ∀ j, LeafMuN (F j)) (hLa : ∀ j, LeafLam (F j))
    (hRe : ∀ j, LeafRecord (XWr j) (S.toIndefData.M j) (F j)) (hN2 : ∀ j, LeafNote2 Cn (F j))
    (hMe : ∀ j, LeafMeasure Cm (D := S.toIndefData.D) (S.toIndefData.XW j) (XWr j) (S.toIndefData.M j) P)
    (hDef : ∀ j, (F j).q' = 0 → LeafDef C1 Cf (F j))
    (hRo : ∀ j, (F j).q' ≠ 0 → LeafRoot (F j)) (hFl : ∀ j, (F j).q' ≠ 0 → LeafFlat Cf (F j))
    (hDg : ∀ j, (F j).q' ≠ 0 → LeafDeg (F j)) (hRh : ∀ j, (F j).q' ≠ 0 → LeafRho (F j))
    (hSh : ∀ j, (F j).q' ≠ 0 → LeafShare (F j)) (hSm : ∀ j, (F j).q' ≠ 0 → LeafSmall (F j))
    (hMs : ∀ j, (F j).q' ≠ 0 → LeafMeans Ca Cb (F j)) (hHS : ∀ j, (F j).q' ≠ 0 → LeafHS (F j))
    (hSu : ∀ j, (F j).q' ≠ 0 → LeafSum (F j)) (hI13 : ∀ j, (F j).q' ≠ 0 → CrudeSizeBound (F j))
    (hEp : ∀ j, (F j).q' ≠ 0 → LeafEps (F j)) (hDs : ∀ j, (F j).q' ≠ 0 → LeafDescent (F j))
    (hPh : ∀ j, (F j).q' ≠ 0 → LeafPh (F j)) (hGm : ∀ j, (F j).q' ≠ 0 → LeafGmin (F j))
    (hCP : ∀ j, (F j).q' ≠ 0 → CompParams Ca Cb (F j)) (hT : ScaleTies Zs P F) :
    S.toIndefData.L3 (Zs.num (slopeBoundConstant Ca Cb Cf Cc C1 Cm) CH) :=
  slope_bound_of_conditions Ca Cb Cf Cc C1 Cm Cn hCa hCb hCf hCc hC1 hCm S.toIndefData Zs CH P F XWr hKL hCN hFE hDi hNo hPg
    hFa hDF hEx hCu hSB hBR hMN hLa hRe hN2 hMe hDef hRo hFl hDg hRh hSh hSm hMs hHS hSu hI13 hEp hDs hPh hGm hCP
    (IndefRows.D_pos S) (fun j => IndefRows.dW_eq S wf j) S.frames hT
end Formalism.L2.Indef.Tree
