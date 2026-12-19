-- Prove2me | solution 1 for CVQKD.Parallel.Reconciliation.FiniteClassicalKernel.mapDensity_distance_le
-- status  : ACCEPTED   (prove)
-- author  : @Anthony Leverrier
-- created : 2026-12-19T08:31:38.760613+00:00
-- url     : https://prove2.me/submissions/408681cb-bb55-4af0-b395-743784f462de

import Definitions.hex_cb.hex_5a.Def_CVQKD_Compat_QuantumInfo
import Definitions.hex_5e.hex_a3.Def_CVQKD_Parallel_Reconciliation_PrehashIntegral
import Definitions.hex_4b.hex_d3.Def_CVQKD_Parallel_Reconciliation_PrehashKernel
import Definitions.hex_e3.hex_33.Def_CVQKD_TraceClass_Hermitian
import Definitions.hex_12.hex_93.Def_CVQKD_TraceClass_PositiveIntegral
import Definitions.hex_62.hex_34.Def_CVQKD_TraceClass_TraceNorm
import Theorems.hex_09.hex_33.Thm_CVQKD_Parallel_Reconciliation_densityIntegral_sub_norm_le

noncomputable section

/-! Finite classical outputs are finite-indexed families of the existing
`HermitianTC E`. A kernel acts on the full retained continuous record, and the
same explicit positive integral is used for a real state and its witness. -/
set_option backward.isDefEq.respectTransparency false
open scoped BigOperators ComplexOrder
open MeasureTheory Filter TopologicalSpace
open CVQKD
open CVQKD.Parallel
open CVQKD.Parallel.Reconciliation
open CVQKD.TraceClass CVQKD.TraceClass.HermitianTC ContinuousLinearMap
variable {X I E : Type*} [MeasurableSpace X] [Fintype I]
  {μ : Measure X}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E] [SeparableSpace E]
open CVQKD.Parallel.Reconciliation.FiniteClassicalKernel

theorem solution (K : FiniteClassicalKernel X I)
    {f g : X → HermitianTC E} (hf : Integrable f μ) (hg : Integrable g μ)
    (hfp : ∀ᵐ x ∂μ, Positive (f x)) (hgp : ∀ᵐ x ∂μ, Positive (g x)) :
    (∑ i, ‖K.mapDensity f μ i - K.mapDensity g μ i‖) ≤
      ∫ x, ‖f x - g x‖ ∂μ := by
  have hei (i : I) : Integrable (fun x => K.weight i x * ‖f x - g x‖) μ := by
    have hi := (K.integrable_weighted hf i).sub (K.integrable_weighted hg i)
    convert hi.norm using 1
    funext x
    change K.weight i x * ‖f x - g x‖ = ‖K.weight i x • f x - K.weight i x • g x‖
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (K.nonneg i x)]
  calc
    _ ≤ ∑ i, ∫ x, K.weight i x * ‖f x - g x‖ ∂μ := by
      apply Finset.sum_le_sum
      intro i _
      have h := densityIntegral_sub_norm_le (K.integrable_weighted hf i)
        (K.integrable_weighted hg i)
        (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hfp)
        (selectedDensity_positive (Eventually.of_forall (K.nonneg i)) hgp)
      simpa only [mapDensity, selectedDensity, ← smul_sub, norm_smul,
        Real.norm_of_nonneg (K.nonneg i _)] using h
    _ = ∫ x, ∑ i, K.weight i x * ‖f x - g x‖ ∂μ :=
      (integral_finsetSum _ (fun i _ => hei i)).symm
    _ ≤ ∫ x, ‖f x - g x‖ ∂μ := by
      apply integral_mono (integrable_finsetSum _ (fun i _ => hei i)) (hf.sub hg).norm
      intro x
      change (∑ i, K.weight i x * ‖f x - g x‖) ≤ ‖f x - g x‖
      rw [← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (K.total_le_one x) (norm_nonneg _)).trans_eq
        (one_mul _)
