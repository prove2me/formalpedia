-- Prove2me | solution 1 for Formalism.MainNotions.CayleySignature.AdmF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:02:58.260699+00:00
-- url     : https://prove2.me/submissions/de30956e-7cc7-4d2a-be40-1d77de7c4ebe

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
import Theorems.hex_fc.hex_f2.Thm_Formalism_MainNotions_CayleySignature_capelli_identities_admissible
import Theorems.hex_41.hex_8b.Thm_Formalism_MainNotions_CayleySignature_fock_pair_admissible
import Theorems.hex_c2.hex_0e.Thm_Formalism_MainNotions_CayleySignature_theta_norm_family_of_linked
import Theorems.hex_22.hex_ef.Thm_Formalism_MainNotions_CayleySignature_theta_condition_family_of_linked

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
namespace CayleySignature
theorem _root_.solution (c0 : ℝ) (pK : PX.KFinDecayF Fm c0) (h30F : PlaceDegreeData.FamilyLowestKTypeFormula Fm) (h30D : PlaceDegreeData.FamilyDiscreteSeriesDecay Fm)
    (l4 : CayleySignature.admF4 Fm) (l5 : CayleySignature.admF5 Fm) (l6 : CayleySignature.admF6 Fm) (l7 : CayleySignature.admF7 Fm) (l10 : CayleySignature.FamilyRowsCountHypothesis Fm) :
    CayleySignature.AdmF Fm c0 :=
  ⟨CayleySignature.theta_norm_family_of_linked Fm h30F, CayleySignature.theta_condition_family_of_linked Fm h30D, pK, l4, l5, l6, l7, fun _ _ => CayleySignature.capelli_identities_admissible _,
    fun _ _ => CayleySignature.fock_pair_admissible _, l10⟩
end CayleySignature
end Formalism.MainNotions
