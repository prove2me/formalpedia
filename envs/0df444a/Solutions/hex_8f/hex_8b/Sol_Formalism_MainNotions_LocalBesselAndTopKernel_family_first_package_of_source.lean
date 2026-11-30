-- Prove2me | solution 1 for Formalism.MainNotions.LocalBesselAndTopKernel.family_first_package_of_source
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T09:08:21.626375+00:00
-- url     : https://prove2.me/submissions/ec9e2d25-6718-4625-8065-94b6a875334c

import Definitions.hex_46.hex_ee.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RadialChainStatements
import Definitions.hex_5c.hex_c2.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThinScalesBound
import Definitions.hex_cd.hex_60.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ChainLength
import Definitions.hex_51.hex_34.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LocalBesselAndTopKernel
import Definitions.hex_e3.hex_3a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AuxiliaryNormPrimes
import Definitions.hex_93.hex_c8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_MassAndBranchingHypotheses
import Definitions.hex_ff.hex_4d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NonGenericAndKTwoTheorems
import Definitions.hex_2d.hex_13.Def_Formalism_SharpRestriction_CuspSpanNormBounds_LatticeIndexAndWeightTheory
import Definitions.hex_9e.hex_a8.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UniformConstantsAndStatements
import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_c4.hex_d9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_OnePlaceEstimates
import Definitions.hex_5e.hex_3c.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleySignature
import Definitions.hex_c2.hex_5d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FrobeniusProjectedBounds
import Definitions.hex_16.hex_cc.Def_Formalism_SharpRestriction_CuspSpanNormBounds_AdmissibleBoundsFromSource
import Definitions.hex_5d.hex_0b.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PExtra
import Definitions.hex_b4.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_SBridge
import Definitions.hex_60.hex_b2.Def_Formalism_YangianSpanCharacter_YangianRelationFirst
import Definitions.hex_16.hex_2d.Def_Formalism_FormalDegreeBessel_FinalG
import Definitions.hex_23.hex_0b.Def_Formalism_FormalDegreeBessel_FinalDS
import Definitions.hex_35.hex_35.Def_Formalism_FormalDegreeBessel_FinalIO
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Theorems.hex_60.hex_44.Thm_Formalism_MainNotions_LocalBesselAndTopKernel_local_model_admissible_of_source
import Theorems.hex_c5.hex_80.Thm_Formalism_MainNotions_LocalBesselAndTopKernel_top_bound_of_part_T
import Theorems.hex_13.hex_9e.Thm_Formalism_MainNotions_LocalBesselAndTopKernel_theorem_A_of_source
import Theorems.hex_b8.hex_33.Thm_Formalism_MainNotions_under_a
import Theorems.hex_69.hex_a9.Thm_Formalism_MainNotions_LocalBesselAndTopKernel_family_nonvanishing_of_gap
import Theorems.hex_19.hex_d1.Thm_Formalism_YangianSpanCharacter_Final_E_GGProd
import Theorems.hex_73.hex_69.Thm_Formalism_YangianSpanCharacter_Final_E_GGRatio


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions
open Formalism.BasicNotions Formalism.MainNotions.S NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {eps : ℝ} (Fm : Formalism.MainNotions.FamP eps)
namespace Formalism.MainNotions
namespace LocalBesselAndTopKernel
theorem _root_.solution (X : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)) (Cw : ℝ)
    (Y : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x) u u', LoopTie (Fm.D x i) (Fm.L x i) (X x hx i) u u' Cw)
    (Z : ∀ x (hx : Fm.x1 < x) (i : Fm.Ix x), LocalSplitGroups.TermLocs (Fm.D x i) (X x hx i))
    (cN : ∀ x (i : Fm.Ix x), (Fm.D x i).what₂.Word → (Fm.D x i).what₂.Word → ℝ)
    (Vm : ∀ k r, ValMap k r) (C0 Cg cb Cu cT CT Ca Cq CA CA' settingGapConstant : ℝ) (x₀ : ℝ) (i₀ : Fm.Ix x₀)
    (h1 : 1 ≤ sCl Fm) (h48C : settingGapConstant ≤ sCl Fm)
    (pExp : PX.ExpF Fm) (p2a : PX.TwoAF Fm) (pM : PX.ModelBasics) (pDec : PX.FamilyExpansionWithConstants Fm C0 Cg cb Cu cT CT Ca)
    (pDens : PX.DensF Fm) (pCnt : PX.CntF Fm Z cN) (pForm : PX.FormF Fm X Cw Y Vm C0 Cg cb Cu cT CT)
    (pArith : PX.ArithF Fm cN C0 Cg cb Cu cT CT) (pRk : PX.RanksF Fm C0 Cg cb Cu cT CT)
    (lSchur : LocalBesselAndTopKernel.UnfoldingCount Fm) (lWitt : LocalBesselAndTopKernel.FamilySpectralWeights) (familyMassFirstBound : LocalBesselAndTopKernel.FamilyMultiplicityOneHypothesis Fm) (lWeyl : LocalBesselAndTopKernel.FirstSizeStatement)
    (iSW : LocalBesselAndTopKernel.LocalGenericDensity Fm)
    (h26 : ThinScalesBound.FamilyThinScalesBound Fm Cq) (h26b : JointEigenvalueBoundsFromAnyDatum.OrbitValuationBound Fm Z cN) (h07 : RadialChainStatements.OrbitValuationBound Fm CA CA' 5 Vm) (h48 : CayleySignature.ConclusionF2 Fm settingGapConstant) :
    LocalBesselAndTopKernel.FirstFiltrationHypotheses Fm X Cw Y Z cN Vm C0 Cg cb Cu cT CT Ca Cq CA CA' :=
  ⟨under_a Fm pExp _ _ _ _ _ _ (fun _ _ h => h),
    under_a Fm p2a _ _ _ _ _ _ (fun _ _ h =>
      ⟨fun u u' Φ hS _ hs => h u u' Φ hS hs, Formalism.YangianSpanCharacter.Final.E_GGRatio, Formalism.YangianSpanCharacter.Final.E_GGProd⟩),
    LocalBesselAndTopKernel.local_model_admissible_of_source (Fm.D x₀ i₀) Cq pM (h26 x₀ i₀), fun x i => LocalBesselAndTopKernel.top_bound_of_part_T _ _ (h26 x i), lSchur, lWitt, pDec,
    LocalBesselAndTopKernel.family_nonvanishing_of_gap Fm _ _ _ _ _ _ settingGapConstant h1 h48C h48, familyMassFirstBound,
    fun x i => LocalBesselAndTopKernel.theorem_A_of_source _ _ _ _ (h07 x i), pDens, h26b, pCnt, pForm, pArith, iSW, lWeyl, pRk⟩
end LocalBesselAndTopKernel
end Formalism.MainNotions
