-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_trace_eq
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:13:40.112607+00:00
-- url     : https://prove2.me/submissions/2e83d7f5-1d95-40e7-83e6-a5209c891220

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap

noncomputable section

/-! A concrete finite classical transition: first sample an independent seed,
then apply a fixed measurable deterministic output and acceptance rule. The
resulting family retains the seed in its public index. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical
open MeasureTheory
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
variable {X J F : Type*} [MeasurableSpace X] [Fintype J] [Fintype F]
  [MeasurableSpace J] [MeasurableSingletonClass J]
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC Filter
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [TopologicalSpace.SeparableSpace E] {μ : Measure X}
open CVQKD.Parallel.Reconciliation.FiniteClassicalKernel
set_option linter.unusedSectionVars false

theorem solution (K : FiniteClassicalKernel X J)
    {w : X → HermitianTC E} (hwi : Integrable w μ)
    (hwp : ∀ᵐ x ∂μ, Positive (w x)) :
    (∑ j, realTrace (K.mapDensity w μ j)) =
      ∫ x, (∑ j, K.weight j x) * realTrace (w x) ∂μ := by
  have hti (j : J) : Integrable (fun x => K.weight j x * realTrace (w x)) μ := by
    have h := traceCLM.integrable_comp (K.integrable_weighted hwi j)
    change Integrable (fun x => realTrace (selectedDensity (K.weight j) w x)) μ at h
    simpa only [selectedDensity, map_smul, smul_eq_mul] using h
  calc
    _ = ∑ j, ∫ x, K.weight j x * realTrace (w x) ∂μ := by
      apply Finset.sum_congr rfl
      intro j _
      rw [FiniteClassicalKernel.mapDensity, densityIntegral_trace (K.integrable_weighted hwi j)
        (selectedDensity_positive (Eventually.of_forall (K.nonneg j)) hwp)]
      simp only [selectedDensity, map_smul, smul_eq_mul]
    _ = ∫ x, ∑ j, K.weight j x * realTrace (w x) ∂μ :=
      (integral_finsetSum _ (fun j _ => hti j)).symm
    _ = _ := by simp_rw [Finset.sum_mul]
