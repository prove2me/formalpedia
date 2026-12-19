-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.norm_eq_sSup_finiteCompressionNorms
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:19:29.577017+00:00
-- url     : https://prove2.me/submissions/4fad4a5a-06e4-401d-be75-0aea06b12fe2

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_02.hex_37.Def_CVQKD_TraceClass_Isometry
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_41.hex_a7.Thm_CVQKD_TraceClass_HermitianTC_exists_finiteImage_approx
import Theorems.hex_dc.hex_72.Thm_CVQKD_TraceClass_HermitianTC_finiteCompressionNorms_nonempty
import Theorems.hex_53.hex_f8.Thm_CVQKD_TraceClass_HermitianTC_matrixOf_traceNorm

noncomputable section

section
/-! The Hermitian trace norm is exactly the supremum of the ordinary matrix
trace norms of all finite orthonormal compressions. The ambient Hilbert space
is arbitrary and complete; no finite-dimensional or separability assumption is
made. The proof uses finite square-root-column approximation. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
namespace CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

private theorem compressedMatrix_traceNorm_le {m : ℕ}
    (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H) (T : HermitianTC H) :
    (compressedMatrix J T).traceNorm ≤ ‖T‖ := by
  rw [compressedMatrix, matrixOf_traceNorm]
  exact sandwichMap_contraction _ (by simpa using isometry_norm_le J) T

/-- Finite compressions approach the full trace norm from below. -/
private theorem exists_compressedMatrix_traceNorm_gt (T : HermitianTC H) {ε : ℝ} (hε : 0 < ε) :
    ∃ (m : ℕ) (J : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] H),
      ‖T‖ - ε < (compressedMatrix J T).traceNorm := by
  obtain ⟨m, J, S, hS⟩ := exists_finiteImage_approx T (half_pos hε)
  refine ⟨m, J, ?_⟩
  rw [compressedMatrix, matrixOf_traceNorm]
  have h₁ : ‖T‖ ≤ ‖T - sandwichMap J.toContinuousLinearMap S‖ + ‖S‖ := by
    simpa only [sandwichMap_isometry_norm, norm_sub_rev, add_comm] using
      norm_le_insert (sandwichMap J.toContinuousLinearMap S) T
  have h₂ : ‖S - sandwichMap J.toContinuousLinearMap.adjoint T‖ < ε / 2 := by
    rw [← sandwichMap_adjoint_isometry J S, ← map_sub]
    apply (sandwichMap_contraction _ (by simpa using isometry_norm_le J) _).trans_lt
    simpa only [norm_sub_rev] using hS
  have h₃ := norm_le_insert (sandwichMap J.toContinuousLinearMap.adjoint T) S
  rw [norm_sub_rev (sandwichMap J.toContinuousLinearMap.adjoint T) S] at h₃
  linarith

private theorem finiteCompressionNorms_bddAbove (T : HermitianTC H) :
    BddAbove (finiteCompressionNorms T) := by
  refine ⟨‖T‖, ?_⟩
  rintro r ⟨m, J, rfl⟩
  exact compressedMatrix_traceNorm_le J T
end CVQKD.TraceClass.HermitianTC
end

/-! The Hermitian trace norm is exactly the supremum of the ordinary matrix
trace norms of all finite orthonormal compressions. The ambient Hilbert space
is arbitrary and complete; no finite-dimensional or separability assumption is
made. The proof uses finite square-root-column approximation. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open CVQKD.Operator ContinuousLinearMap InnerProductSpace
variable {H G : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]

theorem solution (T : HermitianTC H) :
    ‖T‖ = sSup (finiteCompressionNorms T) := by
  apply le_antisymm
  · apply le_of_forall_pos_le_add
    intro ε hε
    obtain ⟨m, J, hJ⟩ := exists_compressedMatrix_traceNorm_gt T hε
    have h := le_csSup (finiteCompressionNorms_bddAbove T)
      (show (compressedMatrix J T).traceNorm ∈ finiteCompressionNorms T from ⟨m, J, rfl⟩)
    linarith
  · exact csSup_le (finiteCompressionNorms_nonempty T) (fun _ h => by
      obtain ⟨m, J, rfl⟩ := h
      exact compressedMatrix_traceNorm_le J T)
