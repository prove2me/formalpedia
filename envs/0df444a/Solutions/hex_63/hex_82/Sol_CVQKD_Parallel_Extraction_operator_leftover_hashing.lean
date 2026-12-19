-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.operator_leftover_hashing
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:20:25.385092+00:00
-- url     : https://prove2.me/submissions/2cae842c-4bdc-4aba-9c9c-280c80eb6fc2

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_7c.hex_47.Thm_CVQKD_Parallel_Extraction_compression_domination
import Theorems.hex_fe.hex_94.Thm_CVQKD_Parallel_Extraction_compression_trace_le
import Theorems.hex_29.hex_aa.Thm_CVQKD_Parallel_Extraction_exists_common_finiteCompression_blockNorm
import Theorems.hex_ae.hex_bf.Thm_CVQKD_Parallel_Extraction_finite_leftover_hashing
import Theorems.hex_d7.hex_e8.Thm_CVQKD_Parallel_Extraction_secrecyDefect_approximation
import Theorems.hex_1d.hex_6a.Thm_CVQKD_Parallel_Extraction_secrecyDefect_isometry

noncomputable section

/-! Operator-domination leftover hashing for arbitrary complete complex Hilbert
spaces. No rank restriction, support inverse or trace-class completeness occurs. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F]
  [DecidableEq K] [Nonempty K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (hh : TwoUniversal p h)
    (ω : Z → HermitianTC E) (S : HermitianTC E)
    (hω : ∀ z, Positive (ω z)) (hS : Positive S) (hdom : ∀ z, Positive (S - ω z)) :
    secrecyDefect p h ω ≤
      (1 / 2 : ℝ) * Real.sqrt ((Fintype.card K : ℝ) * realTrace S * ∑ z, realTrace (ω z)) := by
  apply le_of_forall_pos_le_add
  intro ε hε
  obtain ⟨m, U, hU⟩ := exists_common_finiteCompression_blockNorm ω hε
  let C := sandwichMap U.toContinuousLinearMap.adjoint
  let J := sandwichMap U.toContinuousLinearMap
  let ωc := fun z => C (ω z)
  have hωc (z : Z) : Positive (ωc z) := sandwichMap_positive _ (hω z)
  have hSc : Positive (C S) := sandwichMap_positive _ hS
  have hdomc (z : Z) : Positive (C S - ωc z) := compression_domination U (hdom z)
  have hfin := finite_leftover_hashing p hp h hh ωc (C S) hωc hSc hdomc
  have htr : realTrace (C S) ≤ realTrace S := compression_trace_le U hS
  have hm : (∑ z, realTrace (ωc z)) ≤ ∑ z, realTrace (ω z) :=
    Finset.sum_le_sum (fun z _ => compression_trace_le U (hω z))
  have harg : (Fintype.card K : ℝ) * realTrace (C S) * ∑ z, realTrace (ωc z) ≤
      (Fintype.card K : ℝ) * realTrace S * ∑ z, realTrace (ω z) :=
    mul_le_mul (mul_le_mul_of_nonneg_left htr (Nat.cast_nonneg _)) hm
      (Finset.sum_nonneg (fun z _ => (hωc z).trace_nonneg))
      (mul_nonneg (Nat.cast_nonneg _) hS.trace_nonneg)
  have hbound := hfin.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt harg) (by norm_num))
  have he : secrecyDefect p h (fun z => J (ωc z)) = secrecyDefect p h ωc :=
    secrecyDefect_isometry J (sandwichMap_isometry_norm U) p h ωc
  have ha := secrecyDefect_approximation p hp h ω (fun z => J (ωc z))
  rw [he] at ha
  change blockNorm (fun z => ω z - J (ωc z)) < ε at hU
  linarith
