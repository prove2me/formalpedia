-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SecJC.measurable_inn
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:28:47.615967+00:00
-- url     : https://prove2.me/submissions/b5b00f28-d234-423f-a4eb-f75a5112dd8d

import Mathlib
import Definitions.hex_00.hex_c1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_KFiniteVectors_LocallyConstantMajorants_SmoothMajorants_Bounds
import Definitions.hex_71.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRightTranslate
import Definitions.hex_9a.hex_b9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VolumeSingularMatricesZero
import Definitions.hex_a4.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SecondIntegrandOfBound
import Theorems.hex_ef.hex_1e.Thm_GlobalTheory_CompanionTheory_SecJC_continuous_psiC
import Theorems.hex_02.hex_4c.Thm_GlobalTheory_CompanionTheory_SecJC_continuous_blk
import Theorems.hex_8b.hex_54.Thm_GlobalTheory_CompanionTheory_SecJC_measurable_rowv
import Theorems.hex_25.hex_39.Thm_GroundTheory_Automorphic_AutomorphicForm_IsAutomorphicForm_continuous
import Theorems.hex_ab.hex_2f.Thm_GroundTheory_Automorphic_FourierWhittaker_IsUSmooth_continuous
import Theorems.hex_8e.hex_80.Thm_GroundTheory_Automorphic_IsExpLieAlgebra_IsTestFunction_continuous
import Theorems.hex_43.hex_54.Thm_GroundTheory_Automorphic_Reduction_IsUnitriangular_mul
import Theorems.hex_ca.hex_2c.Thm_GroundTheory_Automorphic_Spherical_Bdd_mul
import Theorems.hex_5a.hex_0f.Thm_GroundTheory_Automorphic_Spherical_MBdd_mul
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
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
theorem _root_.solution (Ψ : Sw) (g : GL (Fin 3) ℂ) :
    Measurable (fun p : M22 × ℂ => inn Ψ g (Matrix.of p.1) p.2) := by
  have hA : Continuous (fun q : (M22 × ℂ) × ((Fin 2 → ℂ) × ℂ) =>
      (Matrix.of.symm (Matrix.of q.1.1 * blk q.2.1 * (g : Matrix (Fin 3) (Fin 3) ℂ)) : M23)) := by
    have h1 : Continuous (fun q : (M22 × ℂ) × ((Fin 2 → ℂ) × ℂ) => (Matrix.of q.1.1 : Matrix (Fin 2) (Fin 2) ℂ)) :=
      continuous_fst.comp continuous_fst
    have h2 : Continuous (fun q : (M22 × ℂ) × ((Fin 2 → ℂ) × ℂ) => blk q.2.1) :=
      continuous_blk.comp (continuous_fst.comp continuous_snd)
    exact (h1.matrix_mul h2).matrix_mul continuous_const
  have hF : Measurable (fun q : (M22 × ℂ) × ((Fin 2 → ℂ) × ℂ) =>
      Ψ (Matrix.of.symm (Matrix.of q.1.1 * blk q.2.1 * (g : Matrix (Fin 3) (Fin 3) ℂ)),
        rowv q.1.2 q.2.2 (Matrix.of q.1.1)) * psiC (-(q.2.1 1)) * psiC (-q.2.2)) := by
    refine ((Ψ.continuous.measurable.comp (hA.measurable.prodMk measurable_rowv)).mul ?_).mul ?_
    · exact (continuous_psiC.comp (by fun_prop)).measurable
    · exact (continuous_psiC.comp (by fun_prop)).measurable
  exact (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
end GlobalTheory.CompanionTheory.SecJC
