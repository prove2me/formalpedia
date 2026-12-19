-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_mass_partition
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:31.494731+00:00
-- url     : https://prove2.me/submissions/f94f97ba-c127-45db-813c-1a7ea70cd9e5

import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Definitions.hex_f5.hex_92.Def_CVQKD_TraceClass_TraceNormMap
import Theorems.hex_2d.hex_79.Thm_CVQKD_Parallel_Reconciliation_FiniteClassicalKernel_weighted_mapDensity_trace

noncomputable section

/-! Retain an actual Option-valued decoded output in a finite classical kernel.
Existence on accepted support is proved by callers, not silently totalised. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators Classical ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.Parallel.Reconciliation.FiniteClassicalKernel
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC
variable {X I A : Type*} [MeasurableSpace X] [Fintype I] [Fintype A] [DecidableEq A]
  [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [SeparableSpace E] {μ : Measure X}
omit [Fintype A] [DecidableEq A] [MeasurableSpace (Option A)] [MeasurableSingletonClass (Option A)]

theorem solution {J : Type*} [Fintype J]
    (K : FiniteClassicalKernel X I) (L : FiniteClassicalKernel X J)
    (hKL : ∀ x, (∑ i, K.weight i x) + (∑ j, L.weight j x) = 1)
    {w : X → HermitianTC E} (hi : Integrable w μ)
    (hp : ∀ᵐ x ∂μ, Positive (w x)) :
    (∑ i, realTrace (K.mapDensity w μ i)) + (∑ j, realTrace (L.mapDensity w μ j)) =
      ∫ x, realTrace (w x) ∂μ := by
  have hki (i : I) : Integrable (fun x => K.weight i x * realTrace (w x)) μ := by
    have h := traceCLM.integrable_comp (K.integrable_weighted hi i)
    change Integrable (fun x => realTrace (selectedDensity (K.weight i) w x)) μ at h
    simpa only [selectedDensity, map_smul, smul_eq_mul] using h
  have hli (j : J) : Integrable (fun x => L.weight j x * realTrace (w x)) μ := by
    have h := traceCLM.integrable_comp (L.integrable_weighted hi j)
    change Integrable (fun x => realTrace (selectedDensity (L.weight j) w x)) μ at h
    simpa only [selectedDensity, map_smul, smul_eq_mul] using h
  have hk : Integrable (fun x => (∑ i, K.weight i x) * realTrace (w x)) μ := by
    simpa only [Finset.sum_mul] using integrable_finsetSum Finset.univ (fun i _ => hki i)
  have hl : Integrable (fun x => (∑ j, L.weight j x) * realTrace (w x)) μ := by
    simpa only [Finset.sum_mul] using integrable_finsetSum Finset.univ (fun j _ => hli j)
  have hK := weighted_mapDensity_trace K (fun _ => 1) hi hp
  have hL := weighted_mapDensity_trace L (fun _ => 1) hi hp
  simp only [one_mul] at hK hL
  rw [hK, hL, ← integral_add hk hl]
  simp only [← add_mul, hKL, one_mul]
