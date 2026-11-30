-- Prove2me | solution 1 for Formalism.L2.Indef.Tree.slope_bound_single_lift
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T08:36:12.488727+00:00
-- url     : https://prove2.me/submissions/73ef0964-9afc-46c2-96c3-bb895f294a66

import Mathlib
import Definitions.hex_a4.hex_b5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefSide
import Definitions.hex_e5.hex_42.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefUse
import Definitions.hex_00.hex_f5.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefExample
import Definitions.hex_76.hex_50.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_IndefiniteTreeX
import Definitions.hex_cd.hex_b0.Def_Formalism_MeanHeightDescent_DivisionInequalityWithCovolume
import Definitions.hex_e8.hex_c3.Def_Formalism_MeanHeightDescent_CovolumeFullAssemblyWeighted
import Definitions.hex_9f.hex_ea.Def_Formalism_ThetaSupremumBounds_LiftOperatorBoundOfFockJet
import Definitions.hex_ab.hex_0f.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_SlopeBoundSingleLiftOfDefinitions
import Theorems.hex_1c.hex_b7.Thm_Formalism_L2_Indef_Tree_slope_bound_single_lift_of_definitions
import Theorems.hex_d6.hex_b1.Thm_Formalism_L2_Indef_Tree_slope_bound_single_lift_composed
import Theorems.hex_36.hex_78.Thm_Formalism_DivisionValues_ReductionFirst_main
import Theorems.hex_cb.hex_30.Thm_UpperTheory_Reformulated_B_SelectionLemmas_main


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
theorem _root_.solution {K : Type} [Field K] [NumberField K] [StarRing K] [IsTotallyComplex K]
    (Ca Cb Cf Cc C1 Cm Cn : ℝ) (hCa : 0 ≤ Ca) (hCb : 0 ≤ Cb) (hCf : 0 ≤ Cf) (hCc : 0 ≤ Cc) (hC1 : 0 ≤ C1)
    (hCm : 0 ≤ Cm) (d D : ℕ) (hD : 0 < D) (hdD : d = D) (XW XWr : InfinitePlace K → Matrix (Fin d) (Fin d) ℂ)
    (M : Submodule (𝓞 K) (Fin d → K)) (hM : Submodule.IsLattice K M) (P : SlopeBoundParameters) (F : SlopeBoundLiftData K P)
    (hKL : LeafKL P) (hCN : LeafCN P) (hFE : LeafFE P) (hDi : LeafDiff P) (hNo : LeafNorm P)
    (hPg : PageParams P) (hFa : FacParams Cf F) (hDF : LeafDegFlat Cc F) (hEx : LeafExport Cf F)
    (hCu : LeafCut F) (hSB : LeafShareBad F) (hBR : LeafBadRows F) (hMN : LeafMuN F) (hLa : LeafLam F)
    (hRe : LeafRecord XWr M F) (hN2 : LeafNote2 Cn F) (hMe : LeafMeasure Cm (D := D) XW XWr M P)
    (hdef : F.q' = 0 → LeafDef C1 Cf F)
    (hcomp : F.q' ≠ 0 → LeafRoot F ∧ LeafFlat Cf F ∧ LeafDeg F ∧ LeafRho F ∧ LeafShare F ∧ LeafSmall F ∧
      LeafMeans Ca Cb F ∧ LeafHS F ∧ LeafSum F ∧ CrudeSizeBound F ∧ LeafEps F ∧ LeafDescent F ∧ LeafPh F ∧
      LeafGmin F ∧ CompParams Ca Cb F) :
    Formalism.DivisionValues.lcv XW M / (D : ℝ) ≤ F.main + slopeBoundConstant Ca Cb Cf Cc C1 Cm * (P.B0 * P.llx) := by
  by_cases hq : F.q' = 0
  · exact slope_bound_single_lift_of_definitions Ca Cb Cf Cc C1 Cm Cn hCa hCb hCf hCc hC1 hCm d D hD hdD XW XWr M hM P F hKL hCN hFE hDi hNo
      hPg hFa hDF hEx hCu hSB hBR hMN hLa hRe hN2 hMe hq (hdef hq)
  · exact slope_bound_single_lift_composed Ca Cb Cf Cc C1 Cm Cn hCa hCb hCf hCc hC1 hCm d D hD hdD XW XWr M hM P F hKL hCN hFE hDi hNo
      hPg hFa hDF hEx hCu hSB hBR hMN hLa hRe hN2 hMe (hcomp hq)
end Formalism.L2.Indef.Tree
