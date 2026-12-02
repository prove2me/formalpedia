-- Prove2me | solution 1 for HilbertSchmidtOperatorSpace.leftMulHS_pdSet
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:36:36.364012+00:00
-- url     : https://prove2.me/submissions/5f465a58-4666-45d5-a5a6-7a64552917e4

import Definitions.hex_31.hex_ac.Def_Quantum_TraceInequality_GeneralizedPerspectiveFunction
import Mathlib.Analysis.InnerProductSpace.Trace
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_93.hex_53.Def_Quantum_TraceInequality_HilbertSchmidtOperatorSpace
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero



set_option autoImplicit true
open HilbertSchmidtOperatorSpace
open LownerHeinzTheorem
universe u
noncomputable section
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [FiniteDimensional ℂ ℋ]
namespace HilbertSchmidtOperatorSpace
theorem _root_.solution [ContinuousFunctionalCalculus ℝ (QuantumState.B ℋ) IsSelfAdjoint]
    [Nontrivial (QuantumState.B ℋ)]
    {A : QuantumState.B ℋ} (hA : A ∈ GeneralizedPerspectiveFunction.pdSet (ℋ := ℋ)) :
    leftMulHS (ℋ := ℋ) A ∈ GeneralizedPerspectiveFunction.pdSet (ℋ := HSOp ℋ) := by
  rcases hA with ⟨hA_sa, hA_spec⟩
  have hleft_sa : IsSelfAdjoint (leftMulHS (ℋ := ℋ) A) := by
    change star (leftMulHS (ℋ := ℋ) A) = leftMulHS (ℋ := ℋ) A
    simp [hA_sa.star_eq, leftMulHS_star (ℋ := ℋ) A]
  letI : Nontrivial (HSOp ℋ) := by
    delta HSOp
    infer_instance
  letI : Nontrivial (HSOp ℋ →L[ℂ] HSOp ℋ) := inferInstance
  refine ⟨?_, ?_⟩
  · exact hleft_sa
  · rcases (CFC.exists_pos_algebraMap_le_iff (A := (ℋ →L[ℂ] ℋ)) (a := A) (ha :=
      hA_sa)).2 hA_spec
      with ⟨r, hr, hrA⟩
    refine (CFC.exists_pos_algebraMap_le_iff
      (A := (HSOp ℋ →L[ℂ] HSOp ℋ)) (a := leftMulHS (ℋ := ℋ) A) (ha := hleft_sa)).1 ?_
    refine ⟨r, hr, ?_⟩
    simpa [Algebra.algebraMap_eq_smul_one, leftMulHS_real_smul_one (r := r)] using
      leftMulHS_le_leftMulHS (ℋ := ℋ) hrA
end HilbertSchmidtOperatorSpace
