-- Prove2me | solution 1 for LiebAndoTrace.pdSet_convexCombo_transport
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-02T00:36:41.364681+00:00
-- url     : https://prove2.me/submissions/e11ee375-3bfe-49f2-a50a-665d294743ba

import Definitions.hex_b2.hex_1b.Def_Quantum_TraceInequality_LiebAndo_HSBridgeCore
import Definitions.hex_23.hex_5d.Def_Quantum_TraceInequality_LiebAndo_PositiveDefiniteGeometry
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
open LiebAndoTrace
universe u
open LownerHeinzTheorem
open GeneralizedPerspectiveFunction
open HilbertSchmidtOperatorSpace
open OperatorGeometricMean
open Module.End Polynomial
variable {ℋ : Type u}
variable [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ]
variable [FiniteDimensional ℂ ℋ] [Nontrivial ℋ]
attribute [local instance] LiebAndoTrace.geometryNonnegSpectrumClass
omit [FiniteDimensional ℂ ℋ]
namespace LiebAndoTrace
theorem _root_.solution {A B : (ℋ →L[ℂ] ℋ)} {t : ℝ}
    (hA : A ∈ pdSet (ℋ := ℋ)) (hB : B ∈ pdSet (ℋ := ℋ))
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ((1 - t) • A + t • B) ∈ pdSet (ℋ := ℋ) := by
  rcases hA with ⟨hA_sa, hA_spec⟩
  rcases hB with ⟨hB_sa, hB_spec⟩
  obtain ⟨r, hr, hrA⟩ :=
    (CFC.exists_pos_algebraMap_le_iff (A := (ℋ →L[ℂ] ℋ)) (a := A) hA_sa).2 hA_spec
  have hA_strict : IsStrictlyPositive A :=
    CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mpr
      ⟨hA_sa, (CFC.exists_pos_algebraMap_le_iff (a := A) hA_sa).1 ⟨r, hr, hrA⟩⟩
  have hB_strict : IsStrictlyPositive B :=
    CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mpr ⟨hB_sa, hB_spec⟩
  have hcombo : IsStrictlyPositive ((1 - t) • A + t • B) := by
    by_cases ht : t = 1
    · subst t
      simpa using hB_strict
    · exact (IsStrictlyPositive.smul (sub_pos.mpr (lt_of_le_of_ne ht1 ht)) hA_strict).add_nonneg
        (smul_nonneg ht0 hB_strict.nonneg)
  change IsSelfAdjoint ((1 - t) • A + t • B) ∧
    spectrum ℝ ((1 - t) • A + t • B) ⊆ Set.Ioi 0
  simpa [Set.subset_def] using
    CStarAlgebra.isStrictlyPositive_iff_isSelfAdjoint_and_spectrum_pos.mp hcombo
end LiebAndoTrace
