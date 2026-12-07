-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.WeilPiRep.const_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:45:13.31831+00:00
-- url     : https://prove2.me/submissions/be5fa83b-d53d-4f26-bc3c-c1d8e9faffba

import Mathlib
import Definitions.hex_44.hex_6c.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocalWhittakerDuality_WSteps
import Definitions.hex_01.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RWConstMul
import Definitions.hex_5b.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NsgDivNorm
import Definitions.hex_c8.hex_16.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnstatedLocalWeilLemma
import Definitions.hex_47.hex_86.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilRepresentationHypothesisStatement
import Definitions.hex_2d.hex_d8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeilInducedRepresentationHypothesis
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_89.hex_1f.Thm_GlobalTheory_CompanionTheory_GL2LocalData_WRepProof_RightRule_mul
import Theorems.hex_af.hex_f5.Thm_GlobalTheory_CompanionTheory_PureTensor_LCC_mul
import Theorems.hex_ab.hex_39.Thm_GlobalTheory_CompanionTheory_SplitRep_Good_mul
import Theorems.hex_ba.hex_de.Thm_GlobalTheory_LocGL_IsTameLift_mul
import Theorems.hex_f1.hex_6f.Thm_GlobalTheory_SmGL_IsSmoothChar_mul
import Theorems.hex_e3.hex_2c.Thm_GlobalTheory_StepData_IntM_mul
import Theorems.hex_b8.hex_77.Thm_GroundTheory_Automorphic_IsStrictUpper_mul_left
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
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.WeilPiRep
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace F] [BorelSpace F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [MeasurableSpace E] [BorelSpace E] [Algebra F E]
namespace GlobalTheory.CompanionTheory.WeilPiRep
theorem _root_.solution {c : Eˣ →* ℂˣ} {f : E → ℂ} (hf : f ∈ SBc F E c) (k : ℂ) :
    (fun y => k * f y) ∈ SBc F E c := by
  have h1 : IsLocallyConstant f := hf.1
  refine ⟨(IsLocallyConstant.const k).mul h1, hf.2.1.mul_left, fun u hu x => ?_⟩
  show k * f (x * (u : E)) = _ * (k * f x)
  rw [hf.2.2 u hu]
  ring
end GlobalTheory.CompanionTheory.WeilPiRep
