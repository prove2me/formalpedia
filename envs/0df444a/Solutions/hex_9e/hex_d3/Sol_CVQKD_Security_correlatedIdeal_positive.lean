-- Prove2me | solution 1 for CVQKD.Security.correlatedIdeal_positive
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:16.445517+00:00
-- url     : https://prove2.me/submissions/9168bc43-a2aa-4249-8406-2434a4deb67f

import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_44.hex_87.Def_CVQKD_Security_FiniteKeys
import Definitions.hex_40.hex_76.Def_CVQKD_Security_PublicKeys
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian

noncomputable section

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

theorem solution (ρ : K × K → HermitianTC E)
    (hρ : ∀ ab, Positive (ρ ab)) (ab : K × K) : Positive (correlatedIdeal ρ ab) := by
  rw [correlatedIdeal_apply]
  split_ifs
  · apply Positive.smul
    · unfold Positive
      rw [map_sum]
      exact ContinuousLinearMap.isPositive_sum _ (fun ab _ => hρ ab)
    · positivity
  · exact ContinuousLinearMap.isPositive_zero
