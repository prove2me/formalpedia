-- Prove2me | solution 1 for CVQKD.SecondSimplification.leakedReference_trace_mass
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T13:25:48.856708+00:00
-- url     : https://prove2.me/submissions/e19409c2-f850-47ee-b18b-06dc55cbafc4

import Definitions.hex_6f.hex_97.Def_CVQKD_Parallel_Reconciliation_PrehashActual
import Definitions.hex_4e.hex_79.Def_CVQKD_Parallel_Reconciliation_PrehashActual_GaussExt
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_82.hex_b7.Def_CVQKD_Parallel_Reconciliation_PrehashLeakage
import Definitions.hex_4e.hex_dd.Def_CVQKD_Parallel_Reconciliation_PrehashReference
import Definitions.hex_bf.hex_77.Def_CVQKD_Parallel_Reconciliation_PrehashSeeded
import Definitions.hex_04.hex_15.Def_CVQKD_Parallel_Reconciliation_Protocol
import Definitions.hex_12.hex_89.Def_CVQKD_Parallel_Reconciliation_Protocol_GaussExt
import Definitions.hex_28.hex_fa.Def_CVQKD_SecondSimplification_TraceNormIntegration
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_18.hex_68.Def_CVQKD_TraceClass_TraceNormBlocks
import Definitions.hex_73.hex_75.Def_CVQKD_TraceClass_TraceNormBlocks_GaussExt

noncomputable section

/-! Actual soft announcements and finite public leakage for subnormalised
positive references. Seed laws and the parameter measure remain probabilities. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder Classical
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.SecondSimplification
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC CVQKD.VirtualSymmetry CVQKD.Parallel.Reconciliation ContinuousLinearMap
variable {L E : Type*} [MeasurableSpace L] {μ : Measure L} [IsProbabilityMeasure μ]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
omit [SeparableSpace E]

theorem solution {C F M : Type*} [Fintype C] [Fintype F]
    [Fintype M] [Nonempty M] (p : F → ℝ) (σ : C → HermitianTC E)
    (hp1 : ∑ f, p f = 1) :
    (∑ c, ∑ f, ∑ m : M, realTrace (leakedReference p σ c f m)) = ∑ c, realTrace (σ c) := by
  have hM : (Fintype.card M : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [leakedReference, map_smul, smul_eq_mul, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul]
  have he (c : C) (f : F) :
      (Fintype.card M : ℝ) * (p f / Fintype.card M * realTrace (σ c)) =
        p f * realTrace (σ c) := by field_simp
  simp_rw [he, ← Finset.sum_mul, hp1, one_mul]
