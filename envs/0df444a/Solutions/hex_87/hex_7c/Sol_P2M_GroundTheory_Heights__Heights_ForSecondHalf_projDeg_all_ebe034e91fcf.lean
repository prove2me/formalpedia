-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ForSecondHalf_projDeg_all_ebe034e91fcf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-19T01:27:55.082597+00:00
-- url     : https://prove2.me/submissions/8c86c309-fbcf-4136-9ae7-184f6e0c964e

import Mathlib
import Definitions.hex_15.hex_20.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Imports
import Definitions.hex_90.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_Assembly
import Definitions.hex_b3.hex_e8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ProjDeg
import Definitions.hex_65.hex_06.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_PFnDegRelDeg
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_93.hex_e1.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PDivPushForward
import Definitions.hex_8e.hex_03.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_PContractRelDimLe
import Definitions.hex_a6.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_NumericalSegre
import Definitions.hex_29.hex_0c.Def_GroundTheory_HeightsAndTheta_Heights_LocalFiniteness_NumbersDVRC3ResidualContractionComponent
import Definitions.hex_7a.hex_31.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ContractMixedField
import Definitions.hex_60.hex_b1.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ImageArithClosed
import Definitions.hex_01.hex_a9.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_GeoNum
import Definitions.hex_1b.hex_4d.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ExistsUnique
import Definitions.hex_e1.hex_fa.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_ProjContract
import Definitions.hex_d0.hex_b8.Def_GroundTheory_HeightsAndTheta_Heights_OrbitLimits_Multilin
import Definitions.hex_80.hex_67.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_FibreDim
import Definitions.hex_d7.hex_96.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_PtsIntegrable
import Definitions.hex_7d.hex_81.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemilocMaxIdeals
import Definitions.hex_d8.hex_7a.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemilocResidueDeg
import Definitions.hex_46.hex_be.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemilocResidueFibreDim
import Definitions.hex_3c.hex_d4.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemilocResidueAdjoin
import Definitions.hex_7b.hex_17.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PSemilocResidueFrac
import Definitions.hex_3f.hex_f6.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreDivSupp
import Definitions.hex_63.hex_39.Def_GroundTheory_HeightsAndTheta_Heights_Intersections_PFibreOverFinite
import Definitions.hex_8f.hex_3d.Def_GroundTheory_HeightsAndTheta_Heights_SemipositiveHeights_SemilocResidueDegOfFibreIncomp
import Theorems.hex_19.hex_8b.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ContractRelDimLe_proof_46b509c2b5c3
import Theorems.hex_5c.hex_7e.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_DivPushForward_proof_9e976d16f87d
import Theorems.hex_a3.hex_92.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_ProjectionFormulaDegree_of_divPushForward_e407c21c1d5e
import Theorems.hex_2b.hex_95.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_DivPushForwardLocalZero_46e0905013ab
import Theorems.hex_08.hex_83.Thm_P2M_GroundTheory_Heights__Heights_Targets_FnDegRelDeg_proof_da2fc6ee9918
import Theorems.hex_85.hex_78.Thm_P2M_GroundTheory_Heights__Heights_Targets_ProjDeg_of_found_b5eb3426f62c


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.ForSecondHalf
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.Inter
namespace GroundTheory.Heights₂.Heights.ForSecondHalf
theorem _root_.solution :
    ∀ (F : Type) [Field F] (K : Type) [Fintype K] (ι : K → Type) [∀ k, Fintype (ι k)]
      (K' : Type) [Fintype K'] (ι' : K' → Type) [∀ k, Fintype (ι' k)],
      ReciprocityTheory.ChartRestriction.G.AI.I1.ProjDegStatement F ι ι' := by
  intro F _ K _ ι _ K' _ ι' _
  exact GroundTheory.Heights₂.Heights.Targets.ProjDeg.of_found
    (GroundTheory.Heights₂.Heights.FieldNumbers.ProjectionFormulaDegree.of_divPushForward
      (GroundTheory.Heights₂.Heights.FieldNumbers.DivPushForward.proof
        GroundTheory.Heights₂.Heights.FieldNumbers.ContractRelDimLe.proof
        GroundTheory.Heights₂.Heights.NumbersDVR.DivPushForwardLocalZero))
    GroundTheory.Heights₂.Heights.Targets.FnDegRelDeg.proof F ι ι'
end GroundTheory.Heights₂.Heights.ForSecondHalf
