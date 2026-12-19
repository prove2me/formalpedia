-- Prove2me | solution 1 for CVQKD.Parallel.Extraction.compression_domination
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:18:10.578087+00:00
-- url     : https://prove2.me/submissions/4d19b3aa-7966-4f47-8d9a-c5fc740f0bdb

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

/-! Common finite compressions in the genuine trace norm. Limits are taken
at already-existing operators; no completeness of HermitianTC is assumed. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Extraction
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap InnerProductSpace
variable {E J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [Fintype J]

theorem solution {m : ℕ} (U : EuclideanSpace ℂ (Fin m) →ₗᵢ[ℂ] E)
    {T S : HermitianTC E} (h : Positive (S - T)) :
    Positive (sandwichMap U.toContinuousLinearMap.adjoint S -
      sandwichMap U.toContinuousLinearMap.adjoint T) := by
  rw [← map_sub]
  exact sandwichMap_positive _ h
