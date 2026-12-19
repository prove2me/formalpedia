-- Prove2me | solution 1 for CVQKD.Discrete.verified_errors
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T09:06:07.053493+00:00
-- url     : https://prove2.me/submissions/e62d7b7e-7242-4c5a-827c-412f3dfc3764

import Definitions.hex_c0.hex_46.Def_CVQKD_Discrete_Protocol_Reduction
import Definitions.hex_2a.hex_32.Def_CVQKD_Discrete_Protocol_Verification
import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_13.hex_47.Def_CVQKD_Parallel_Extraction_Collision
import Definitions.hex_8e.hex_25.Def_CVQKD_Parallel_Extraction_Whitening
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_53.hex_36.Def_CVQKD_TraceClass_TraceNormCharacterization
import Definitions.hex_a5.hex_99.Def_CVQKD_TraceClass_TraceNormFinite

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
open scoped BigOperators ComplexOrder Classical ENNReal
open MeasureTheory Filter TopologicalSpace CVQKD.Security
open CVQKD.Parallel.Extraction CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
open CVQKD
open CVQKD.Discrete
variable {X J Z V Tag : Type*} [MeasurableSpace X] [Fintype J] [Fintype Z]
  [Fintype V] [Fintype Tag] [DecidableEq Tag]
variable [DecidableEq Z]

theorem solution (R : FiniteClassicalKernel X ((Z × Z) × J))
    (p : V → ℝ) (hp : ProbabilityWeights p) (v : V → Z → Tag)
    (hv : TwoUniversal p v) (x : X) :
    ∑ i, errorWeight i * (verified R p hp v).weight i x ≤ (Fintype.card Tag : ℝ)⁻¹ := by
  refine le_trans ?_ (mul_le_of_le_one_left (by positivity : 0 ≤ (Fintype.card Tag : ℝ)⁻¹)
    (R.total_le_one x))
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Finset.sum_mul,Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro ab _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_le_sum
  intro j _
  by_cases h : ab.1 = ab.2
  · simp only [errorWeight,h,if_true,zero_mul,Finset.sum_const_zero]
    exact mul_nonneg (R.nonneg _ _) (by positivity)
  simp only [errorWeight,h,if_false,one_mul,verified,← Finset.mul_sum,verify_total]
  exact mul_le_mul_of_nonneg_left (hv _ _ h) (R.nonneg _ _)
