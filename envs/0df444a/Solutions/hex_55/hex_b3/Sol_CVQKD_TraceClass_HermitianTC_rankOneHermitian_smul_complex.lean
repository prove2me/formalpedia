-- Prove2me | solution 1 for CVQKD.TraceClass.HermitianTC.rankOneHermitian_smul_complex
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:16:29.528756+00:00
-- url     : https://prove2.me/submissions/ab8af46c-e324-41aa-bb69-11d8467768ef

import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_b0.hex_9c.Def_CVQKD_TraceClass_TraceNormApproximation
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

noncomputable section

/-! Positive series converge in the genuine trace norm when their ambient
operator sum and scalar trace sum agree. Completeness of the trace-class
subtype is neither assumed nor used. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.TraceClass
open CVQKD.TraceClass.HermitianTC
open ContinuousLinearMap
variable {I H : Type*}
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

theorem solution (c : ℂ) (x : H) :
    rankOneHermitian (c • x) = ‖c‖ ^ 2 • rankOneHermitian x := by
  apply operator_injective
  ext y
  simp only [rankOneHermitian_operator, map_smul, smul_apply,
    InnerProductSpace.rankOne_apply, inner_smul_left]
  change c • ((starRingEnd ℂ c * inner ℂ x y) • x) =
    ((‖c‖ ^ 2 : ℝ) : ℂ) • (inner ℂ x y • x)
  simp only [smul_smul]
  congr 1
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
  ring
