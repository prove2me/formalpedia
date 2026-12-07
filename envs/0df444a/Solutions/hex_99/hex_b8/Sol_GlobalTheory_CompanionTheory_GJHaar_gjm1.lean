-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.GJHaar.gjm1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:05:40.842859+00:00
-- url     : https://prove2.me/submissions/c4cb703c-4d2c-4fb3-a394-10be37d2bd7a

import Mathlib
import Definitions.hex_8f.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WhittakerFunctionalEquationAdditive
import Definitions.hex_32.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GodementJacquetMinusOne
import Theorems.hex_a5.hex_01.Thm_GlobalTheory_CompanionTheory_GJHaar_measurableEmbedding_ch
import Theorems.hex_38.hex_69.Thm_GlobalTheory_CompanionTheory_GJHaar_measurable_rho
import Theorems.hex_a7.hex_35.Thm_GlobalTheory_CompanionTheory_GJHaar_lintegral_hG
import Theorems.hex_fa.hex_ea.Thm_GlobalTheory_CompanionTheory_GJHaar_lintegral_ent
import Theorems.hex_4b.hex_27.Thm_GlobalTheory_CompanionTheory_GJHaar_lintegral_subst
import Theorems.hex_d6.hex_7a.Thm_GlobalTheory_CompanionTheory_GJHaar_integrand_eq
import Theorems.hex_16.hex_81.Thm_GlobalTheory_CompanionTheory_GJHaar_ae_ne
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_af.hex_3d.Thm_GroundTheory_LocalField_IsCharacter_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix GroundTheory.LocalField GroundTheory.Automorphic Ad3 Ad3.K.GL2LocalData
open scoped ValuativeRel ENNReal NNReal
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GJHaar
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
namespace GlobalTheory.CompanionTheory.GJHaar
theorem _root_.solution : GJm1 := by
  intro F _ _ _ _ _ _ ψ _ f hf
  have hE : Measurable (Function.extend ch (rho * f) (0 : (Fin 2 × Fin 2 → F) → ℝ≥0∞)) :=
    measurableEmbedding_ch.measurable_extend (measurable_rho.mul hf) measurable_const
  rw [lintegral_hG ψ f hf, lintegral_ent ψ _ hE]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_ne ψ] with r hr
  rw [lintegral_subst ψ hr (r 0) fun b a => Function.extend ch (rho * f) 0 (ent r b a)]
  refine lintegral_congr fun x => lintegral_congr fun y => ?_
  exact integrand_eq f hr x y
end GlobalTheory.CompanionTheory.GJHaar
