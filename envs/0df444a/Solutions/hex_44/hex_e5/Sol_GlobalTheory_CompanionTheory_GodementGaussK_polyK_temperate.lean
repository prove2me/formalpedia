-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GodementGaussK.polyK_temperate
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T15:05:32.132416+00:00
-- url     : https://prove2.me/submissions/3d4654d7-902f-4e8a-bc54-e2f782b9b4fe

import Mathlib
import Definitions.hex_a0.hex_8f.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_TemperedDerivatives_StepsD
import Definitions.hex_de.hex_84.Def_GroundTheory_GlobalFields_TateThesis_GaussianSchwartz
import Definitions.hex_fe.hex_28.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerivativeGaussian
import Theorems.hex_76.hex_26.Thm_Ad3_K_LC_crd_temperate
import Theorems.hex_13.hex_45.Thm_Ad3_K_LC_crdc_temperate
import Theorems.hex_68.hex_a9.Thm_Ad3_K_LC_crqc_temperate
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_96.hex_0f.Thm_GroundTheory_Automorphic_Spherical_Bdd_add
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_98.hex_11.Thm_GroundTheory_LocalField_CongrData_add
import Theorems.hex_3d.hex_56.Thm_GroundTheory_LocalField_IsCharacter_add
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3.K.LC
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GodementGaussK
namespace GlobalTheory.CompanionTheory.GodementGaussK
theorem _root_.solution (k : ℕ) : (polyK k).HasTemperateGrowth := by
  have h1 : (fun p => crd 0 0 p * crd 1 1 p - crd 0 1 p * crd 1 0 p).HasTemperateGrowth :=
    ((crd_temperate 0 0).mul (crd_temperate 1 1)).sub ((crd_temperate 0 1).mul (crd_temperate 1 0))
  have h2 : (fun p => crqc 0 p * crdc 0 0 p + crqc 1 p * crdc 1 0 p).HasTemperateGrowth :=
    ((crqc_temperate 0).mul (crdc_temperate 0 0)).add ((crqc_temperate 1).mul (crdc_temperate 1 0))
  exact (h1.pow _).mul (h2.pow _)
end GlobalTheory.CompanionTheory.GodementGaussK
