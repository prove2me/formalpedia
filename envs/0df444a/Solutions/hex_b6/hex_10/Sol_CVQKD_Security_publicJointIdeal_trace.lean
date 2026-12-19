-- Prove2me | solution 1 for CVQKD.Security.publicJointIdeal_trace
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:33:29.464631+00:00
-- url     : https://prove2.me/submissions/2fe2ab89-a7af-4eb0-9da2-191dfbbaacce

import Definitions.hex_da.hex_9a.Def_CVQKD_Parallel_Extraction_Blocks
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_60.hex_d6.Def_CVQKD_TraceClass_Blocks
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks

noncomputable section

section
/-! Positivity, actual retained marginals and exact total mass for the literal
joint-key/abort state. These establish that the distance endpoint compares
physical subnormalised states and that no abort mass is silently discarded. -/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
namespace CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction

variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

private theorem correlatedIdeal_trace [Nonempty K] (ρ : K × K → HermitianTC E) :
    realTrace (diagonalAssembly (correlatedIdeal ρ)) = ∑ ab, realTrace (ρ ab) := by
  simp only [diagonalAssembly_trace, Fintype.sum_prod_type, correlatedIdeal_apply]
  rw [Finset.sum_comm]
  simp only [apply_ite realTrace, map_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true, map_smul, smul_eq_mul, map_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.mpr (Fintype.card_ne_zero)), one_mul]
end CVQKD.Security
end

/-! Positivity, actual retained marginals and exact total mass for the literal
joint-key/abort state. These establish that the distance endpoint compares
physical subnormalised states and that no abort mass is silently discarded. -/
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Security
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.Parallel.Extraction
variable {Z K F E : Type*} [Fintype Z] [Fintype K] [Fintype F] [DecidableEq K]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]

theorem solution [Nonempty K] (p : F → ℝ) (hp : ProbabilityWeights p)
    (h : F → Z → K) (ρ : Z × Z → HermitianTC E) :
    realTrace (publicJointIdeal p h ρ) = ∑ zz, realTrace (ρ zz) := by
  have he (f : F) : (∑ ab, realTrace (correlatedIdeal (pairHash (h f) ρ) ab)) =
      ∑ zz, realTrace (ρ zz) := by
    rw [← diagonalAssembly_trace, correlatedIdeal_trace, ← map_sum, pairHash,
      sum_pushforward, map_sum]
  simp only [publicJointIdeal, diagonalAssembly_trace, Fintype.sum_prod_type,
    publicJointIdealBlocks, map_smul, smul_eq_mul, ← Finset.mul_sum]
  simp only [Fintype.sum_prod_type] at he
  simp_rw [he]
  rw [← Finset.sum_mul, hp.2, one_mul]
