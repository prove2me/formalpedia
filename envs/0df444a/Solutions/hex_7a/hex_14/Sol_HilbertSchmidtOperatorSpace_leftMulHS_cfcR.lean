-- Prove2me | solution 1 for HilbertSchmidtOperatorSpace.leftMulHS_cfcR
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:51:46.405509+00:00
-- url     : https://prove2.me/submissions/c23e324e-70ef-4862-9a9c-501403d840c4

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
theorem _root_.solution
    (f : ℝ → ℝ) (A : QuantumState.B ℋ) (hA : IsSelfAdjoint A)
    (hf : ContinuousOn f (spectrum ℝ A)) :
    leftMulHS (cfcR f A) =
      cfcR f (leftMulHS A) := by
  rcases subsingleton_or_nontrivial (QuantumState.B ℋ) with h | h
  · haveI : Subsingleton (HSOp ℋ) := h
    ext x
    exact Subsingleton.elim _ _
  · let φ : (ℋ →L[ℂ] ℋ) →⋆ₐ[ℝ] (HSOp ℋ →L[ℂ] HSOp ℋ) := leftMulHSStarAlgHom (ℋ := ℋ)
    have hφ : Continuous φ := by
      exact LinearMap.continuous_of_finiteDimensional (leftMulHSLinearMap (ℋ := ℋ))
    have hφA : IsSelfAdjoint (φ A) := hA.map φ
    have hmap := StarAlgHom.map_cfc (φ := φ) (f := f) (a := A)
      (hf := hf) (hφ := hφ) (ha := hA) (hφa := hφA)
    dsimp only [φ, leftMulHSStarAlgHom] at hmap
    simpa [cfcR] using hmap
end HilbertSchmidtOperatorSpace
