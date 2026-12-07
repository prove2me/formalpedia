-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SecJC.measurable_secI
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:33:32.110108+00:00
-- url     : https://prove2.me/submissions/dc1a5009-af3f-4266-b25e-26966a753009

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_71.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightTranslate
import Definitions.hex_9a.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumeSingularMatricesZero
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Theorems.hex_df.hex_b8.Thm_GlobalTheory_CompanionTheory_SecJC_measurable_ph
import Theorems.hex_68.hex_77.Thm_GlobalTheory_CompanionTheory_SecJC_continuous_det
import Theorems.hex_57.hex_c6.Thm_GlobalTheory_CompanionTheory_SecJC_measurable_inn
import Theorems.hex_ef.hex_6f.Thm_GroundTheory_Automorphic_AdelicGLn_continuous_det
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
noncomputable section
open MeasureTheory Matrix
open Ad3.K Ad3.K.LC Ad3.K.LC.B
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SecJC
namespace GlobalTheory.CompanionTheory.SecJC
theorem _root_.solution (k : ℕ) (Ψ : Sw) (g : GL (Fin 3) ℂ) : Measurable (secI k Ψ g) := by
  have hd : Measurable (fun p : M22 × ℂ => (Matrix.of p.1).det) :=
    continuous_det.measurable.comp measurable_fst
  unfold secI
  refine (((measurable_inn Ψ g).mul ((measurable_ph _).comp measurable_snd)).mul
    ((measurable_ph _).comp hd)).mul ?_
  exact Complex.measurable_ofReal.comp ((measurable_norm.comp hd).pow_const _)
end GlobalTheory.CompanionTheory.SecJC
