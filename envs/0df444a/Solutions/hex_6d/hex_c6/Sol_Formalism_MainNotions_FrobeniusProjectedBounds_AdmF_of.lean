-- Prove2me | solution 1 for Formalism.MainNotions.FrobeniusProjectedBounds.AdmF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T00:14:49.335226+00:00
-- url     : https://prove2.me/submissions/95199741-8e32-422e-824e-d8e31a7418b0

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
import Theorems.hex_13.hex_12.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_stabiliser_family_of_definite
import Theorems.hex_ab.hex_c4.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_injectivity_family_of_theorem
import Theorems.hex_ec.hex_0b.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_family_ev_bound_of_source
import Theorems.hex_ce.hex_e4.Thm_Formalism_MainNotions_FrobeniusProjectedBounds_norm_bound_family_of_theorem
import Theorems.hex_1d.hex_8d.Thm_Formalism_MainNotions_UniformConstantsAndStatements_family_ev_bound_of_source
import Theorems.hex_54.hex_1f.Thm_Formalism_MainNotions_LatticeIndexAndWeightTheory_norm_bound_family_of_theorem
import Theorems.hex_02.hex_45.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_stabiliser_family_of_definite
import Theorems.hex_88.hex_36.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_family_ev_bound_of_source
import Theorems.hex_7a.hex_5d.Thm_Formalism_MainNotions_AdmissibleBoundsFromSource_norm_bound_family_of_theorem
import Theorems.hex_a7.hex_48.Thm_Formalism_MainNotions_under_b
import Theorems.hex_c0.hex_30.Thm_Formalism_MainNotions_under_bG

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
namespace FrobeniusProjectedBounds
theorem _root_.solution (At : ∀ x, Fm.x1 < x → ∀ i : Fm.Ix x, TermTie (Fm.D x i)) (g : UniformConstantsAndStatements.Given) (C1 C2 A cL cN CN CE c7 : ℝ)
    (hCl : 2 < sCl Fm) (hC' : 1 ≤ sC' Fm) (hA : 1 ≤ A) (h0 : 0 ≤ C1) (h1 : C1 ≤ A) (h2 : C2 ≤ A)
    (pExp : PX.ExpF Fm) (p2a : PX.TwoAF Fm) (familyVolumeLowerBound : PX.FamilyVanishingCondition Fm) (pId : PX.IdCellF Fm) (pG : PX.GDrF Fm At)
    (h29 : NonGenericAndKTwoTheorems.Conclusion2Family Fm) (h28 : AuxiliaryNormPrimes.OrbitValuationBound Fm cL)
    (h27b : LocalBesselAndTopKernel.TheoremThreePassage Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT C1) (h27c : LocalBesselAndTopKernel.FamilyLowestKType Fm g.C0 g.Cg g.cb g.Cu g.cT g.CT C2)
    (hN1 : UniformConstantsAndStatements.ConclusionF1 Fm g cN CN) (hN2 : UniformConstantsAndStatements.ConclusionF2 Fm g CE)
    (hCount : FrobeniusProjectedBounds.admF7 Fm g.Cg g.cb g.Cu g.cT g.CT g.C0 c7) :
    FrobeniusProjectedBounds.AdmF Fm At g.Cg g.cb g.Cu g.cT g.CT g.C0 cL cN CN CE c7 :=
  ⟨under_b Fm pExp _ _ _ _ _ _ (fun _ _ h => h),
    under_b Fm p2a _ _ _ _ _ _ (fun _ _ h u u' Φ hS _ hs => h u u' Φ hS hs),
    FrobeniusProjectedBounds.stabiliser_family_of_definite Fm _ _ _ _ _ _ hC' h29,
    FrobeniusProjectedBounds.injectivity_family_of_theorem Fm _ _ _ _ _ _ C1 C2 A cL hCl hC' hA h0 h1 h2 h27b h27c h28,
    FrobeniusProjectedBounds.family_ev_bound_of_source Fm g _ _ hN1, FrobeniusProjectedBounds.norm_bound_family_of_theorem Fm g _ hN2, hCount,
    under_b Fm familyVolumeLowerBound _ _ _ _ _ _ (fun _ _ h => h), under_b Fm pId _ _ _ _ _ _ (fun _ _ h => h),
    under_bG Fm pG _ _ _ _ _ _ (fun _ _ _ h u u' t ht => (h u u' t ht).1)⟩
end FrobeniusProjectedBounds
end Formalism.MainNotions
