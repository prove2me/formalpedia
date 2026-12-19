-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.finite_leftover_hashing
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:55.390846+00:00
-- url     : https://prove2.me/submissions/34399465-ae75-40d6-8002-36df00473931

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Theorems.hex_cd.hex_f5.Thm_CVQKD_Parallel_Extraction_hashDeviation_eq
import Theorems.hex_d1.hex_58.Thm_CVQKD_Parallel_Extraction_matrix_leftover_hashing
import Theorems.hex_5f.hex_89.Thm_CVQKD_Parallel_Extraction_secrecyDefect_eq
import Theorems.hex_7b.hex_9f.Thm_CVQKD_TraceClass_HermitianTC_ofMatrix_traceNorm

noncomputable section

section
/-! Exact finite-dimensional operator-domination leftover hashing.
The common positive bound is unnormalized and may be singular. -/

set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
namespace CVQKD.Parallel.Extraction

variable {Z K F I : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K] [Fintype I] [DecidableEq I]

open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

omit [Nonempty K] in
/-- Exact matrix-to-operator difference bridge; uses the actual retained marginal. -/
private theorem ofMatrix_hashDeviation (g : Z → K) (A : Z → HermitianMat I ℂ) (k : K) :
    ofMatrix (hashDeviation g A k) =
      pushforward g (fun z => ofMatrix (A z)) k -
        (Fintype.card K : ℝ)⁻¹ • ∑ z, ofMatrix (A z) := by
  rw [hashDeviation_eq, map_sub, map_smul, map_sum]
  congr 1
  simp only [pushforward, map_sum]
  apply Finset.sum_congr rfl
  intro z _
  split_ifs <;> simp
end CVQKD.Parallel.Extraction
end

/-! Exact finite-dimensional operator-domination leftover hashing.
The common positive bound is unnormalized and may be singular. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
variable {Z K F I : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K] [Fintype I] [DecidableEq I]
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC (EuclideanSpace ℂ I)) (S : HermitianTC (EuclideanSpace ℂ I))
    (hω : ∀ z, Positive (ω z)) (hS : Positive S) (hdom : ∀ z, Positive (S - ω z)) :
    secrecyDefect p h ω ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * realTrace S * ∑ z, realTrace (ω z)) := by
  let A : Z → HermitianMat I ℂ := fun z => ⟨matrixOf (ω z), matrixOf_hermitian (ω z)⟩
  let SH : HermitianMat I ℂ := ⟨matrixOf S, matrixOf_hermitian S⟩
  have hA (z : Z) : 0 ≤ A z := HermitianMat.zero_le_iff.mpr (matrixOf_positive (hω z))
  have hSH : 0 ≤ SH := HermitianMat.zero_le_iff.mpr (matrixOf_positive hS)
  have hAS (z : Z) : A z ≤ SH := by
    have hd := matrixOf_positive (hdom z)
    rw [map_sub] at hd
    exact Matrix.le_iff.mpr hd
  have hm := matrix_leftover_hashing p hp h hh A SH hA hSH hAS
  have htrS : SH.trace = realTrace S := matrixOf_trace S
  have htr (z : Z) : (A z).trace = realTrace (ω z) := matrixOf_trace (ω z)
  rw [htrS] at hm
  simp only [htr] at hm
  have hback (z : Z) : ofMatrix (A z) = ω z := ofMatrix_matrixOf (ω z)
  have hn (f : F) (k : K) :
      ‖pushforward (h f) ω k - (Fintype.card K : ℝ)⁻¹ • ∑ z, ω z‖ =
        (hashDeviation (h f) A k).mat.traceNorm := by
    have he := ofMatrix_hashDeviation (h f) A k
    simp only [hback] at he
    rw [← he]
    exact ofMatrix_traceNorm _
  rw [secrecyDefect_eq]
  simp only [hn]
  exact mul_le_mul_of_nonneg_left hm (by norm_num)
